(ns hive-ansatz.export-closure-test
  "A snapshot of a definition and a theorem about it, named by those two
   names only, must be self-contained: the constants the kernel generated for
   the definition (`f.eq_1`, `f.match_1`, `f.eq_def`, `f._sunfold`) travel
   with it. The pure closure is checked over plain data; the kernel case
   imports the file into an env that never ran the proofs. Kernel tests run
   only when ansatz is on the classpath (local.deps.edn)."
  (:require [clojure.test :refer [deftest testing is]]
            [clojure.set :as set]
            [clojure.string :as str]
            [hive-ansatz.snapshot :as snapshot]
            [hive-ansatz.persistence :as persistence]
            [hive-ansatz.ports :as ports])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; ============================================================================
;; Pure closure
;; ============================================================================

(deftest expand-spec-adds-generated-constants
  (let [names ["f" "f.eq_1" "f.eq_2" "f.match_1" "f.eq_def" "f._sunfold"
               "fx" "g.eq_1" "thm" "other" "f.match_1.congr_eq_1"]
        spec  (snapshot/expand-spec {:include #{"f" "thm"}} names)]
    (testing "dotted descendants of included names are added"
      (is (= #{"f" "thm" "f.eq_1" "f.eq_2" "f.match_1" "f.eq_def" "f._sunfold"
               "f.match_1.congr_eq_1"}
             (:include spec))))
    (testing "a name that only shares a string prefix is not a descendant"
      (is (not (contains? (:include spec) "fx"))))
    (testing "constants generated for other decls stay out"
      (is (not (contains? (:include spec) "g.eq_1"))))
    (testing "no :include keeps everything, :generated? false opts out"
      (is (= {} (snapshot/expand-spec {} names)))
      (is (= {:include #{"f"} :generated? false}
             (snapshot/expand-spec {:include #{"f"} :generated? false} names))))))

(deftest missing-refs-names-the-absent-constants
  (is (= ["b.eq_1" "c"] (snapshot/missing-refs ["c" "a" "b.eq_1" "c"] #{"a"})))
  (is (= [] (snapshot/missing-refs ["a"] #{"a"}))))

(defrecord RefPorts [env-names store]
  ports/IProofEnv
  (overlay [_] (vec (vals @env-names)))
  (present? [_ n] (contains? @env-names n))
  (add-decl! [_ d] (swap! env-names assoc (:n d) d) nil)
  (verify [_ d] (every? #(contains? @env-names %) (:refs d)))
  ports/IStaging
  (stage [_] (assoc (->RefPorts (atom @env-names) store) :base @env-names))
  (admit! [_ scratch decls]
    (swap! (:env-names scratch) into (map (juxt :n identity))
           (remove #(contains? @(:env-names scratch) (:n %)) decls))
    {})
  (commit! [_ scratch] (compare-and-set! env-names (:base scratch) @(:env-names scratch)))
  ports/IDeclInfo
  (decl-name [_ d] (:n d))
  (theorem? [_ d] (boolean (:thm d)))
  ports/IDeclRefs
  (refs [_ d] (:refs d))
  ports/IDeclCodec
  (write-decls! [_ path decls] (swap! store assoc path (vec decls)) (count decls))
  (read-decls [_ path] {:header {:format :fake} :decls (get @store path [])}))

(deftest export-by-name-carries-generated-and-import-names-the-missing
  (let [decls [{:n "f"} {:n "f.eq_1"} {:n "f.match_1"}
               {:n "t" :thm true :refs ["f" "f.eq_1" "f.match_1"]}]
        src   (->RefPorts (atom (into {} (map (juxt :n identity)) decls)) (atom {}))
        cold  #(->RefPorts (atom {}) (:store src))]
    (testing "export by the two names closes over the generated constants"
      (let [r (persistence/export! src src src "snap" {:include #{"f" "t"}})]
        (is (= ["f" "f.eq_1" "f.match_1" "t"] (:names r)))
        (let [dst (cold)
              ir  (persistence/import! dst dst dst "snap")]
          (is (:all-verified ir))
          (is (nil? (:missing ir))))))
    (testing "opting out reproduces the old snapshot, and import says what was missing"
      (persistence/export! src src src "bare" {:include #{"f" "t"} :generated? false})
      (let [dst (cold)
            ir  (persistence/import! dst dst dst "bare")]
        (is (not (:all-verified ir)))
        (is (= {"t" ["f.eq_1" "f.match_1"]} (:missing ir)))))))

;; ============================================================================
;; Kernel: a definition with a match and a theorem about it
;; ============================================================================

(defn- adapter [sym]
  (try (requiring-resolve sym) (catch Throwable _ nil)))

(defn- forms
  "The definition (with a match) and a theorem about it, under names unique
   to this call: a kernel session lives as long as the JVM, so a rerun in the
   same REPL may not redeclare a name."
  [f t]
  [(list 'ansatz.core/defn f '[xs :- (List Nat), ys :- (List Nat)] '(List Nat)
         (list 'match-as 'xs '(List Nat) '(List Nat)
               '(nil ys)
               (list 'cons '[x xs'] (list 'List.cons 'x (list f (symbol "xs'") 'ys)))))
   (list 'ansatz.core/theorem t '[ys :- (List Nat)]
         (list '= '(List Nat) (list (list f '(List.nil Nat)) 'ys) 'ys)
         (list 'simp [f]))])

(defn- cold-env
  "A kernel Env holding everything the live env holds except `drop-names`:
   what a JVM that never ran the proofs would have."
  [drop-names]
  (let [env-ns   (requiring-resolve 'ansatz.kernel.env/empty-env)
        add      (requiring-resolve 'ansatz.kernel.env/add-constant)
        quot-on  (requiring-resolve 'ansatz.kernel.env/enable-quot)
        all      (requiring-resolve 'ansatz.kernel.env/all-constants)
        live     ((requiring-resolve 'ansatz.core/env))
        fresh    (reduce (fn [e ci]
                           (if (contains? drop-names (str (.name ci))) e (add e ci)))
                         (env-ns) (all live))]
    (quot-on fresh)))

(defn- cold-ports
  "Ports over an isolated Env atom; verify/add/present? act on it only."
  [kernel-env store]
  (let [lookup (requiring-resolve 'ansatz.kernel.env/lookup)
        from   (requiring-resolve 'ansatz.kernel.name/from-string)
        verifies? (requiring-resolve 'ansatz.kernel.env/verifies?)
        admit  (requiring-resolve 'hive-ansatz.adapters.ansatz/admit)
        ->scratch (requiring-resolve 'hive-ansatz.adapters.ansatz/->ScratchEnv)
        scratch (fn [e] (->scratch (atom e) e))
        live   ((adapter 'hive-ansatz.adapters.ansatz/live-env))
        state  (atom kernel-env)]
    (reify
      ports/IProofEnv
      (overlay [_] [])
      (present? [_ n] (some? (lookup @state (from n))))
      (add-decl! [_ d] (reset! state (.addConstant ^ansatz.kernel.Env @state d)) nil)
      (verify [_ d] (boolean (verifies? @state (.type d) (.value d))))
      ports/IStaging
      (stage [_] (scratch @state))
      (admit! [_ s decls]
        (let [{:keys [env refused]} (admit @(:state s) decls)]
          (when (empty? refused) (reset! (:state s) env))
          refused))
      (commit! [_ s] (compare-and-set! state (:base s) @(:state s)))
      ports/IDeclInfo
      (decl-name [_ d] (ports/decl-name live d))
      (theorem? [_ d] (ports/theorem? live d))
      ports/IDeclRefs
      (refs [_ d] (ports/refs live d))
      ports/IDeclCodec
      (write-decls! [_ path ds] (ports/write-decls! store path ds))
      (read-decls [_ path] (ports/read-decls store path)))))

(deftest ^:kernel export-by-name-reverifies-in-an-env-without-the-proofs
  (let [live-env   (adapter 'hive-ansatz.adapters.ansatz/live-env)
        cbor-codec (adapter 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor-codec)
      (println "SKIP: the ansatz kernel is not on the classpath; the export was not measured")
      (let [env     (live-env)
            codec   (cbor-codec)
            sfx     (System/nanoTime)
            f       (str "hsnap_app" sfx)
            t       (str "hsnap_app_nil" sfx)
            dir     (str (Files/createTempDirectory "export-closure" (make-array FileAttribute 0)))
            all     (fn [] (set (map #(ports/decl-name env %) (ports/overlay env))))
            before  (all)
            _       (when-let [err (ports/define! env (forms (symbol f) (symbol t)))]
                      (throw (ex-info "define failed" err)))
            added   (set/difference (all) before)
            by-name (str dir "/by-name.cbor")
            bare    (str dir "/bare.cbor")
            spec    {:include #{f t}}]
        (testing "the kernel generated constants for the definition"
          (is (every? added [f t]))
          (is (some #(re-matches (re-pattern (str f "\\.(eq_\\d+|match_\\d+|eq_def|_sunfold)")) %)
                    added)))
        (let [r (persistence/export! env env codec by-name spec)]
          (testing "exporting the two names writes the generated constants too"
            (is (set/subset? #{f t (str f ".eq_1") (str f ".match_1")} (set (:names r))))))
        (testing "an env without the proofs adds the snapshot and re-verifies the theorem"
          (let [cold (cold-ports (cold-env added) codec)
                _    (is (false? (ports/present? cold f)))
                ir   (persistence/import! cold cold cold by-name)]
            (is (:all-verified ir) (pr-str ir))
            (is (true? (get-in ir [:results t])))))
        (testing "the bare snapshot fails there, and the report names the missing constant"
          (persistence/export! env env codec bare (assoc spec :generated? false))
          (let [cold (cold-ports (cold-env added) codec)
                ir   (persistence/import! cold cold cold bare)]
            (is (not (:all-verified ir)))
            (is (some #(str/starts-with? % (str f ".")) (get-in ir [:missing t]))
                (pr-str (:missing ir)))))))))
