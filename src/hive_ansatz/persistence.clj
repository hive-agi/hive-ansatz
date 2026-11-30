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
         by-name (into {} (map (fn [d] [(ports/decl-name info d) d])) decls)
         spec (snapshot/expand-spec spec (keys by-name))
         metas (snapshot/select (mapv #(meta-of info %) decls) spec)
         selected (mapv (comp by-name :name) metas)]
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
  "Add absent decls from the snapshot at `path` into the env, then
   kernel-verify EVERY theorem in the snapshot. Returns an ImportReport."
  [env info codec path]
  (let [{:keys [decls]} (ports/read-decls codec path)
        metas (mapv #(meta-of info %) decls)
        plan (snapshot/import-plan metas #(ports/present? env %))
        to-add (set (:add plan))]
    (doseq [d decls
            :when (contains? to-add (ports/decl-name info d))]
      (ports/add-decl! env d))
    (let [results (into {}
                        (for [d decls
                              :when (ports/theorem? info d)]
                          [(ports/decl-name info d)
                           (boolean (ports/verify env d))]))]
      (snapshot/import-report plan results (diagnose-missing env info decls results)))))
