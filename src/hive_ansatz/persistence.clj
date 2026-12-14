(ns hive-ansatz.persistence
  "Effectful boundary of proof persistence: run the pure snapshot plan
   against injected ports (IProofEnv + IDeclInfo + IDeclCodec).

   Trust model: an import is only trusted after :all-verified is true —
   every theorem read from disk is kernel-re-checked in the target env."
  (:require [hive-ansatz.ports :as ports]
            [hive-ansatz.snapshot :as snapshot]))

(defn- meta-of [info decl]
  {:name (ports/decl-name info decl)
   :theorem? (boolean (ports/theorem? info decl))})

(defn export!
  "Snapshot the env's local overlay (filtered by `spec`) to `path`.
   An `:include` is closed over the constants generated for each included
   decl (`<name>.eq_1`, `<name>.match_1`, ...) so the file is self-contained;
   `:generated? false` opts out. Returns an ExportReport."
  ([env info codec path] (export! env info codec path {}))
  ([env info codec path spec]
   (let [decls (ports/overlay env)
         spec (snapshot/expand-spec spec (vec (distinct (map #(ports/decl-name info %) decls))))
         metas (snapshot/select (mapv #(meta-of info %) decls) spec)
         ;; the decl objects themselves, not a map keyed by printed name:
         ;; two decls whose names print alike are both written, never one
         ;; silently standing for the other
         keep (set (map :name metas))
         selected (->> decls
                       (filter #(contains? keep (ports/decl-name info %)))
                       (sort-by #(ports/decl-name info %))
                       vec)]
     (ports/write-decls! codec path selected)
     (snapshot/export-report path metas))))

(defn inspect
  "Read a snapshot without touching the env. Returns {:header .. :metas [..]}."
  [info codec path]
  (let [{:keys [header decls]} (ports/read-decls codec path)]
    {:header header
     :metas (mapv #(meta-of info %) decls)}))

(defn- unresolved-from
  "Walk the refs of decl `root` through the snapshot decls (`by-name`) and
   return the names that neither the snapshot nor the env holds: the
   constants a failed theorem's proof ultimately needs."
  [env info by-name root]
  (loop [todo [root] seen #{} gone #{}]
    (if-let [d (first todo)]
      (let [fresh (remove seen (ports/refs info d))
            in-snap (filter by-name fresh)
            absent (remove (fn [n] (or (by-name n) (ports/present? env n))) fresh)]
        (recur (into (vec (rest todo)) (map by-name) in-snap)
               (into seen fresh)
               (into gone absent)))
      (vec (sort gone)))))

(defn- diagnose-missing
  "For each theorem that failed, the constants its proof (through the
   snapshot's own decls) names that nothing resolves. Empty unless `info`
   also satisfies IDeclRefs."
  [env info decls results]
  (if-not (satisfies? ports/IDeclRefs info)
    {}
    (let [by-name (into {} (map (fn [d] [(ports/decl-name info d) d])) decls)]
      (into {}
            (for [d decls
                  :let [n (ports/decl-name info d)]
                  :when (false? (get results n))
                  :let [gone (unresolved-from env info by-name d)]
                  :when (seq gone)]
              [n gone])))))

(defn import!
  "Install the snapshot at `path` into the env all or nothing. Every decl is
   kernel-checked into a scratch copy of the env (`ports/IStaging`) and
   every theorem re-verified there; the env is changed only when the kernel
   admitted every decl and verified every theorem. A decl whose name the env
   already holds must equal the resident one: a snapshot may not give a
   resident name another meaning (:resident-differs), and an identical
   re-import adds nothing. An env without IStaging is never written to.
   A decl whose prover name is not the name its printed string parses to is
   refused (:name-not-canonical) and the whole snapshot with it: every key of
   the report is that printed string. A decl in the env's reserved verify
   probe namespace is refused (:reserved-name), the whole snapshot with it,
   so no snapshot can squat the name verification runs under. Residency
   (:skipped) is asked of the decl itself (`ports/IDeclResidency`) when the env offers it.
   A theorem the kernel admitted but `ports/verify` answers false for is
   refused :not-verified. Whenever `:installed` is false, `:refused` names a
   reason, and `:added` and `:skipped` are both empty.
   Returns an ImportReport; `:installed` says whether the env changed.
   `:results` is KERNEL ACCEPTANCE (the theorem type-checks in the env the
   snapshot made), not an axiom-closure verdict: a theorem proved from an
   axiom or sorryAx reads true. A level-param rename of a resident decl
   ({u} vs {v}) fails closed as :resident-differs."
  [env info codec path]
  (let [{:keys [decls]} (ports/read-decls codec path)
        metas (mapv #(meta-of info %) decls)
        resident (if (satisfies? ports/IDeclResidency env)
                   (into #{} (comp (filter #(ports/resident? env %))
                                   (map #(ports/decl-name info %)))
                         decls)
                   #(ports/present? env %))
        plan (snapshot/import-plan metas resident)
        theorems (filter #(ports/theorem? info %) decls)]
    (if-not (satisfies? ports/IStaging env)
      (snapshot/import-report plan
                              (into {} (map (fn [d] [(ports/decl-name info d) false])) theorems)
                              {}
                              {:installed false
                               :refused (into {} (map (fn [m] [(:name m) :no-staging])) metas)})
      (let [scratch (ports/stage env)
            refused (ports/admit! env scratch decls)
            verified (into {}
                           (for [d theorems
                                 :let [n (ports/decl-name info d)]]
                             [n (and (empty? refused)
                                     (boolean (ports/verify scratch d)))]))
            ;; every admitted theorem the kernel did not verify is named, so
            ;; installed false is never reasonless
            refused (into refused
                          (when (empty? refused)
                            (for [[n ok] verified :when (not ok)] [n :not-verified])))
            ok? (empty? refused)
            installed (and ok? (boolean (ports/commit! env scratch)))
            results (update-vals verified #(and % installed))
            refused (cond-> refused
                      (and ok? (not installed))
                      (into (map (fn [m] [(:name m) :env-changed])) metas))]
        (snapshot/import-report plan results (diagnose-missing scratch info decls results)
                                {:installed installed :refused refused})))))
