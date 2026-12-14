(ns hive-ansatz.import-verify-first-test
  "import! installs a snapshot all or nothing: a declaration the kernel
   refuses leaves NOTHING of its snapshot in the env, a later snapshot citing
   the refused name is refused, and a snapshot may not give a resident name
   another meaning. Checked over fake ports and over the real kernel (when
   ansatz is on the classpath)."
  (:require [clojure.test :refer [deftest testing is]]
            [hive-ansatz.persistence :as persistence]
            [hive-ansatz.ports :as ports])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; ============================================================================
;; Fake ports: a decl is {:n name :thm? :refs [..] :body any :bad? bool}.
;; The fake kernel refuses a :bad? decl and one naming an absent constant.
;; ============================================================================

(defn- fake-admit [names decls]
  (let [differs (into {} (for [d decls
                               :let [r (get names (:n d))]
                               :when (and r (not= r d))]
                           [(:n d) :resident-differs]))]
    (if (seq differs)
      [names differs]
      (loop [names names pending (remove #(contains? names (:n %)) decls) refused {}]
        (let [ready (filter #(every? names (remove #{(:n %)} (:refs %))) pending)]
          (if (empty? ready)
            [names (into refused (map (fn [d] [(:n d) :unresolved])) pending)]
            (let [bad (filter :bad? ready)
                  good (remove :bad? ready)]
              (recur (into names (map (juxt :n identity)) good)
                     (remove (set ready) pending)
                     (into refused (map (fn [d] [(:n d) :kernel-refused])) bad)))))))))

(defrecord Fake [names store]
  ports/IProofEnv
  (overlay [_] (vec (vals @names)))
  (present? [_ n] (contains? @names n))
  (add-decl! [_ d] (swap! names assoc (:n d) d) nil)
  (verify [_ d] (and (not (:bad? d)) (not (:unverified? d))
                     (every? #(contains? @names %) (:refs d))))
  ports/IStaging
  (stage [_] (assoc (->Fake (atom @names) store) :base @names))
  (admit! [_ scratch decls]
    (let [[after refused] (fake-admit @(:names scratch) decls)]
      (when (empty? refused) (reset! (:names scratch) after))
      refused))
  (commit! [_ scratch] (compare-and-set! names (:base scratch) @(:names scratch)))
  ports/IDeclInfo
  (decl-name [_ d] (:n d))
  (theorem? [_ d] (boolean (:thm? d)))
  ports/IDeclCodec
  (write-decls! [_ path decls] (swap! store assoc path (vec decls)) (count decls))
  (read-decls [_ path] {:header {:format :fake} :decls (get @store path [])}))

(defn- fake-env [] (->Fake (atom {"True" {:n "True"}}) (atom {})))

(defn- import-decls! [env path decls]
  (ports/write-decls! env path decls)
  (persistence/import! env env env path))

(deftest a-rejected-theorem-installs-nothing
  (let [env (fake-env)
        r (import-decls! env "a" [{:n "bad" :thm? true :refs ["True"] :bad? true}])]
    (is (false? (:all-verified r)))
    (is (false? (get-in r [:results "bad"])))
    (is (false? (ports/present? env "bad")) "the refused theorem stays out")
    (testing "a later snapshot citing the refused name is refused too"
      (let [r2 (import-decls! env "b" [{:n "cite" :thm? true :refs ["bad"]}])]
        (is (false? (:all-verified r2)))
        (is (false? (ports/present? env "cite")))))))

(deftest a-valid-declaration-beside-a-rejected-one-is-not-installed
  (let [env (fake-env)
        r (import-decls! env "a" [{:n "ok_def" :refs ["True"]}
                                  {:n "ok_thm" :thm? true :refs ["ok_def"]}
                                  {:n "bad" :thm? true :refs ["ok_def"] :bad? true}])]
    (is (false? (:all-verified r)))
    (is (false? (get-in r [:results "ok_thm"])) "nothing reads as verified when nothing was installed")
    (is (= [] (:added r)))
    (is (not-any? #(ports/present? env %) ["ok_def" "ok_thm" "bad"]))))

(deftest a-theorem-that-fails-verify-is-refused-with-a-reason
  ;; the fake kernel admits it, but verify answers false: the report must say
  ;; why nothing was installed, and nothing may read as skipped
  (let [env (fake-env)
        _ (import-decls! env "base" [{:n "held" :refs ["True"]}])
        before @(:names env)
        r (import-decls! env "a" [{:n "held" :refs ["True"]}
                                  {:n "t" :thm? true :refs ["True"] :unverified? true}])]
    (is (false? (:installed r)) (pr-str r))
    (is (false? (:all-verified r)))
    (is (= :not-verified (get-in r [:refused "t"])) (pr-str r))
    (is (seq (:refused r)) "installed false is never reasonless")
    (is (= [] (:added r)))
    (is (= [] (:skipped r)) "a refusal reports nothing as skipped")
    (is (= before @(:names env)) "delta 0")))

(deftest a-resident-name-may-not-be-given-another-meaning
  (let [env (fake-env)
        sound {:n "Sound" :refs ["True"] :body :always-true}
        x (import-decls! env "x" [sound {:n "X" :thm? true :refs ["Sound"]}])]
    (is (:all-verified x))
    (is (true? (:installed x)))
    (testing "the same name with a different body is refused and installs nothing"
      (let [y (import-decls! env "y" [{:n "Sound" :refs ["True"] :body :never-true}
                                      {:n "Y" :thm? true :refs ["Sound"]}])]
        (is (false? (:all-verified y)))
        (is (= :resident-differs (get-in y [:refused "Sound"])))
        (is (false? (ports/present? env "Y")))
        (is (= sound (get @(:names env) "Sound")) "the resident meaning is untouched")))
    (testing "an identical re-import is a no-op"
      (let [before @(:names env)
            again (persistence/import! env env env "x")]
        (is (:all-verified again))
        (is (= [] (:added again)))
        (is (= before @(:names env)))))))

(deftest an-env-without-staging-is-never-written
  (let [names (atom {})
        env (reify
              ports/IProofEnv
              (overlay [_] [])
              (present? [_ n] (contains? @names n))
              (add-decl! [_ d] (swap! names assoc (:n d) d) nil)
              (verify [_ _] true)
              ports/IDeclInfo
              (decl-name [_ d] (:n d))
              (theorem? [_ d] (boolean (:thm? d)))
              ports/IDeclCodec
              (write-decls! [_ _ ds] (count ds))
              (read-decls [_ _] {:header {} :decls [{:n "t" :thm? true}]}))
        r (persistence/import! env env env "p")]
    (is (false? (:all-verified r)))
    (is (empty? @names))))

;; ============================================================================
;; Kernel
;; ============================================================================

(defn- kernel [sym]
  (try (requiring-resolve sym) (catch Throwable _ nil)))

(deftest ^:kernel the-kernel-installs-a-snapshot-all-or-nothing
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; all-or-nothing import was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            name-of (kernel 'ansatz.kernel.name/from-string)
            const (kernel 'ansatz.kernel.expr/const')
            sort' (kernel 'ansatz.kernel.expr/sort')
            zero @(kernel 'ansatz.kernel.level/zero)
            mk-def (kernel 'ansatz.kernel.env/mk-def)
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            c #(const (name-of %) [])
            prop (sort' zero)
            sfx (System/nanoTime)
            n #(str "hivf_" % sfx)
            dir (str (Files/createTempDirectory "import-verify-first" (make-array FileAttribute 0)))
            write! (fn [file decls]
                     (let [path (str dir "/" file ".cbor")]
                       (ports/write-decls! codec path decls)
                       path))
            import! #(persistence/import! env env codec %)
            ;; a theorem the kernel rejects: False is not a proof of True
            bad (mk-thm (name-of (n "bad")) [] (c "True") (c "False"))
            ok-def (mk-def (name-of (n "okdef")) [] prop (c "True") :hints {:regular 1})
            ok-thm (mk-thm (name-of (n "okthm")) [] (c (n "okdef")) (c "True.intro"))]
        (testing "a rejected theorem installs nothing"
          (let [r (import! (write! "bad" [bad]))]
            (is (false? (:all-verified r)) (pr-str r))
            (is (false? (ports/present? env (n "bad"))))))
        (testing "a valid definition and theorem beside a rejected one are not installed"
          (let [r (import! (write! "mixed" [ok-def ok-thm bad]))]
            (is (false? (:all-verified r)) (pr-str r))
            (is (not-any? #(ports/present? env (n %)) ["okdef" "okthm" "bad"]))))
        (testing "a later snapshot citing the rejected name is refused"
          (let [cite (mk-thm (name-of (n "cite")) [] (c "True") (c (n "bad")))
                r (import! (write! "cite" [cite]))]
            (is (false? (:all-verified r)) (pr-str r))
            (is (false? (ports/present? env (n "cite"))))))
        (testing "the valid pair alone is installed and verified"
          (let [r (import! (write! "good" [ok-def ok-thm]))]
            (is (:all-verified r) (pr-str r))
            (is (true? (get-in r [:results (n "okthm")])))
            (is (ports/present? env (n "okthm")))))
        (testing "a resident name with another body is refused and installs nothing"
          (let [squat (mk-def (name-of (n "okdef")) [] prop (c "False") :hints {:regular 1})
                y (mk-thm (name-of (n "y")) [] (c (n "okdef")) (c "True.intro"))
                r (import! (write! "squat" [squat y]))]
            (is (false? (:all-verified r)) (pr-str r))
            (is (= :resident-differs (get-in r [:refused (n "okdef")])) (pr-str r))
            (is (false? (ports/present? env (n "y"))))))
        (testing "an identical re-import is a no-op"
          (let [r (import! (write! "good-again" [ok-def ok-thm]))]
            (is (:all-verified r) (pr-str r))
            (is (= [] (:added r)))))))))

;; ============================================================================
;; Kernel: universe-polymorphic theorems (every recursive inductive has one)
;; ============================================================================

(defn- cold-kernel-ports
  "Ports over an isolated kernel Env holding everything the live env holds
   except `drop-names`: what a JVM that never defined them would have.
   Staging and admission are the adapter's own (`admit`, `ScratchEnv`).
   `plants` are added UNCHECKED, as a private env could hold anything."
  ([drop-names codec] (cold-kernel-ports drop-names codec []))
  ([drop-names codec plants]
   (let [all (kernel 'ansatz.kernel.env/all-constants)
         add (kernel 'ansatz.kernel.env/add-constant)
         lookup (kernel 'ansatz.kernel.env/lookup)
         from (kernel 'ansatz.kernel.name/from-string)
         admit (kernel 'hive-ansatz.adapters.ansatz/admit)
         ->scratch (kernel 'hive-ansatz.adapters.ansatz/->ScratchEnv)
         live ((kernel 'hive-ansatz.adapters.ansatz/live-env))
         fresh ((kernel 'ansatz.kernel.env/enable-quot)
                (reduce add
                        (reduce (fn [e ci] (if (contains? (into (set drop-names) (map #(str (.name %))) plants)
                                                          (str (.name ci)))
                                             e
                                             (add e ci)))
                                ((kernel 'ansatz.kernel.env/empty-env))
                                (all ((kernel 'ansatz.core/env))))
                        plants))
         state (atom fresh)]
     {:state state
      :ports (reify
               ports/IProofEnv
               (overlay [_] [])
               (present? [_ n] (some? (lookup @state (from n))))
               (add-decl! [_ _] (throw (ex-info "cold ports are written only through commit!" {})))
               (verify [_ d] (ports/verify (->scratch (atom @state) @state) d))
               ports/IStaging
               (stage [_] (->scratch (atom @state) @state))
               (admit! [_ s decls]
                 (let [{:keys [env refused]} (admit @(:state s) decls)]
                   (when (empty? refused) (reset! (:state s) env))
                   refused))
               (commit! [_ s] (compare-and-set! state (:base s) @(:state s)))
               ports/IDeclResidency
               (resident? [_ d] (some? (lookup @state (.name d))))
               ports/IDeclInfo
               (decl-name [_ d] (ports/decl-name live d))
               (theorem? [_ d] (ports/theorem? live d))
               ports/IDeclRefs
               (refs [_ d] (ports/refs live d))
               ports/IDeclCodec
               (write-decls! [_ path ds] (ports/write-decls! codec path ds))
               (read-decls [_ path] (ports/read-decls codec path)))})))

(deftest ^:kernel a-recursive-inductive-round-trips-into-a-cold-env
  ;; X.brecOn.eq of every recursive inductive is universe-polymorphic. A
  ;; verify that drops the level params reads every such theorem false, and
  ;; the all-or-nothing gate then installs nothing.
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; the recursive round trip was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            all-constants (kernel 'ansatz.kernel.env/all-constants)
            level-params #(vec (.levelParams %))
            sfx (System/nanoTime)
            n #(str % sfx)
            dir (str (Files/createTempDirectory "import-recursive" (make-array FileAttribute 0)))
            ln (n "RvLn") ev (n "RvEv") od (n "RvOd") tr (n "RvTr")
            _ (is (nil? (ports/define! env
                          [(list 'ansatz.core/inductive (symbol ln) [] '(z) (list 's ['n (symbol ln)]))
                           (list 'ansatz.core/mutual
                                 (list 'ansatz.core/inductive (symbol ev) [] '(zero) (list 'succ ['o (symbol od)]))
                                 (list 'ansatz.core/inductive (symbol od) [] (list 'succ ['e (symbol ev)])))
                           (list 'ansatz.core/inductive (symbol tr) [] (list 'node ['cs (list 'List (symbol tr))]))])))]
        (doseq [[label include] [["single recursive" #{ln}]
                                 ["mutual" #{ev od}]
                                 ["nested" #{tr}]]]
          (testing (str "a " label " inductive exported and imported cold installs and verifies")
            (let [path (str dir "/" (first include) ".cbor")
                  ex (persistence/export! env env codec path {:include include})
                  decls (:decls (ports/read-decls codec path))
                  thms (filter #(ports/theorem? env %) decls)
                  {:keys [state ports]} (cold-kernel-ports (set (:names ex)) codec)
                  before (count (all-constants @state))
                  r (persistence/import! ports ports ports path)]
              (is (some #(seq (level-params %)) thms) "the snapshot holds a universe-polymorphic theorem")
              (is (some #(re-find #"\.brecOn\.eq$" (ports/decl-name env %)) thms))
              (is (true? (:installed r)) (pr-str (dissoc r :results)))
              (is (true? (:all-verified r)) (pr-str (into {} (remove val) (:results r))))
              (is (= {} (:refused r)))
              (is (= (count thms) (count (:results r))))
              (is (every? true? (vals (:results r))))
              (is (= (count decls) (- (count (all-constants @state)) before)) "delta = decl count"))))))))

(deftest ^:kernel a-universe-polymorphic-theorem-verifies-and-a-false-one-does-not
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; poly verification was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            live @(kernel 'ansatz.core/ansatz-env)
            from (kernel 'ansatz.kernel.name/from-string)
            const (kernel 'ansatz.kernel.expr/const')
            app (kernel 'ansatz.kernel.expr/app)
            forall' (kernel 'ansatz.kernel.expr/forall')
            lam (kernel 'ansatz.kernel.expr/lam)
            bvar (kernel 'ansatz.kernel.expr/bvar)
            sort' (kernel 'ansatz.kernel.expr/sort')
            param (kernel 'ansatz.kernel.level/param)
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            lookup (kernel 'ansatz.kernel.env/lookup)
            u (param (from "u"))
            ;; polyRefl.{u} : ∀ (a : Sort u) (x : a), @Eq.{u} a x x := fun a x => @Eq.refl.{u} a x
            ty (forall' "a" (sort' u) (forall' "x" (bvar 0)
                                               (app (app (app (const (from "Eq") [u]) (bvar 1)) (bvar 0)) (bvar 0))
                                               :default) :default)
            good (lam "a" (sort' u) (lam "x" (bvar 0) (app (app (const (from "Eq.refl") [u]) (bvar 1)) (bvar 0)) :default) :default)
            sfx (System/nanoTime)
            dir (str (Files/createTempDirectory "import-poly" (make-array FileAttribute 0)))
            write! (fn [file decls]
                     (let [path (str dir "/" file ".cbor")]
                       (ports/write-decls! codec path decls)
                       path))
            pn (str "polyRefl" sfx)
            poly (mk-thm (from pn) [(from "u")] ty good)]
        (testing "verify answers the kernel's own admission, level params included"
          (let [scratch (ports/stage env)]
            (is (true? (ports/verify scratch poly)))
            (is (true? (ports/verify env poly)))))
        (testing "a poly theorem whose value does not prove its type reads false"
          (let [bad (mk-thm (from (str "polyBad" sfx)) [(from "u")] ty (const (from "True.intro") []))]
            (is (false? (ports/verify (ports/stage env) bad)))
            (is (false? (ports/verify env bad)))))
        (testing "a theorem citing a level param it does not declare reads false"
          (let [undeclared (mk-thm (from (str "polyUndecl" sfx)) [] ty good)]
            (is (false? (ports/verify (ports/stage env) undeclared)))))
        (testing "import! of polyRefl.{u} installs and verifies it"
          (let [r (persistence/import! env env codec (write! "poly" [poly]))]
            (is (true? (:installed r)) (pr-str r))
            (is (true? (get-in r [:results pn])) (pr-str r))
            (is (some? (lookup @live (from pn))))))))))

;; ============================================================================
;; Kernel: a Name is not its printed string
;; ============================================================================

(deftest ^:kernel a-name-that-does-not-round-trip-installs-nothing
  ;; (Name/mkStr ANONYMOUS "R.law") prints "R.law" but is ONE component, and
  ;; (mkStr Foo "1") prints "Foo.1" but is not (mkNum Foo 1). CBOR carries
  ;; them exactly. A snapshot naming one of them must not install, must not
  ;; read as skipped, and must not attest a theorem under its twin's name.
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; name canonicality was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            live @(kernel 'ansatz.core/ansatz-env)
            env-now #(deref live)
            from (kernel 'ansatz.kernel.name/from-string)
            mk-str (kernel 'ansatz.kernel.name/mk-str)
            mk-num (kernel 'ansatz.kernel.name/mk-num)
            one #(mk-str ((kernel 'ansatz.kernel.name/anonymous)) %)
            const (kernel 'ansatz.kernel.expr/const')
            app (kernel 'ansatz.kernel.expr/app)
            sort' (kernel 'ansatz.kernel.expr/sort')
            zero @(kernel 'ansatz.kernel.level/zero)
            mk-def (kernel 'ansatz.kernel.env/mk-def)
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            mk-opaque (kernel 'ansatz.kernel.env/mk-opaque)
            lookup (kernel 'ansatz.kernel.env/lookup)
            all-constants (kernel 'ansatz.kernel.env/all-constants)
            same-decl? (kernel 'hive-ansatz.adapters.ansatz/same-decl?)
            k #(const % [])
            c #(k (from %))
            prop (sort' zero)
            sorry-of #(app (app (const (from "sorryAx") [zero]) %) (c "Bool.false"))
            sfx (System/nanoTime)
            n #(str % sfx)
            dir (str (Files/createTempDirectory "import-name-canonical" (make-array FileAttribute 0)))
            write! (fn [file decls]
                     (let [path (str dir "/" file ".cbor")]
                       (ports/write-decls! codec path decls)
                       path))
            import! #(persistence/import! env env codec %)
            fails-closed (fn [r before reason names]
                           (is (false? (:installed r)) (pr-str r))
                           (is (false? (:all-verified r)) (pr-str r))
                           (is (= [] (:added r)) (pr-str r))
                           (is (every? false? (vals (:results r))) (pr-str r))
                           (doseq [nm names]
                             (is (= reason (get-in r [:refused nm])) (pr-str r)))
                           (is (identical? before (env-now)) "the live env is unchanged: delta 0"))
            law-s (str "rvH" sfx ".law")
            law (from law-s)
            law-one (one law-s)
            law-true (mk-def law [] prop (c "True") :hints {:regular 1})]
        (testing "the adversarial names print like their twins and are other Names"
          (is (= law-s (str law-one)))
          (is (not= law law-one))
          (let [foo (from "Foo")]
            (is (= (str (mk-num foo 1)) (str (mk-str foo "1"))))
            (is (not= (mk-num foo 1) (mk-str foo "1")))))
        (testing "every constant of the booted env round-trips its printed name"
          (let [all (vec (all-constants (env-now)))]
            (is (< 7000 (count all)) (str (count all) " constants"))
            (is (= [] (mapv #(str (.name %)) (remove #(= (from (str (.name %))) (.name %)) all))))))
        (is (:installed (import! (write! "law" [law-true]))) "the resident hierarchical law := True")
        (testing "a one-component name may not shadow a resident hierarchical name"
          (let [before (env-now)
                law-false (mk-def law-one [] prop (c "False") :hints {:regular 1})
                use (mk-thm (from (n "rvLawUse")) [] (k law-one) (sorry-of (k law-one)))
                r (import! (write! "shadow" [law-false use]))]
            (fails-closed r before :name-not-canonical [law-s])
            (is (= [] (:skipped r)) "the one-component name is not the resident's name")
            (is (nil? (lookup (env-now) law-one)))
            (is (same-decl? law-true (lookup (env-now) law)) "the resident meaning is untouched")))
        (testing "a numeric-component twin may not carry a sorry proof of False"
          (let [foo (from (n "rvFoo"))
                s (str (mk-num foo 1))
                honest (mk-thm (mk-num foo 1) [] (c "True") (c "True.intro"))
                _ (is (:installed (import! (write! "num-honest" [honest]))))
                before (env-now)
                evil (mk-thm (mk-str foo "1") [] (c "False") (sorry-of (c "False")))
                r (import! (write! "num-evil" [evil]))]
            (fails-closed r before :name-not-canonical [s])
            (is (false? (get-in r [:results s])) "no theorem reads verified under the twin's name")
            (is (= [] (:skipped r)))
            (is (nil? (lookup (env-now) (mk-str foo "1"))))))
        (testing "a fresh one-component sorry theorem of False installs nothing, twice"
          (let [s (str "rvR" sfx ".evil")
                path (write! "fresh" [(mk-thm (one s) [] (c "False") (sorry-of (c "False")))])
                before (env-now)]
            (fails-closed (import! path) before :name-not-canonical [s])
            (fails-closed (import! path) before :name-not-canonical [s])))
        (testing "an honest one-component def and a theorem citing it are refused for their name"
          (let [ds (str "rvD" sfx ".d")
                d (mk-def (one ds) [] prop (c "True") :hints {:regular 1})
                t (mk-thm (from (n "rvDt")) [] (k (one ds)) (c "True.intro"))
                before (env-now)]
            (fails-closed (import! (write! "honest-one" [d t])) before :name-not-canonical [ds])))
        (testing "a one-component dep beside its resident hierarchical twin is refused for its name"
          (let [d (mk-def law-one [] prop (c "True") :hints {:regular 1})
                t (mk-thm (from (n "rvTwinT")) [] (k law-one) (c "True.intro"))
                before (env-now)]
            (fails-closed (import! (write! "twin" [d t])) before :name-not-canonical [law-s])))
        (testing "a canonical theorem citing a one-component constant nothing holds is :unresolved"
          (let [t (mk-thm (from (n "rvCite")) [] (k law-one) (c "True.intro"))
                before (env-now)]
            (fails-closed (import! (write! "cite-one" [t])) before :unresolved [(n "rvCite")])))
        (testing "two OPAQUE decls with different values are different decls"
          (let [on (from (n "rvOpq"))
                t (mk-opaque on [] (c "Bool") (c "Bool.true"))
                f (mk-opaque on [] (c "Bool") (c "Bool.false"))]
            (is (false? (same-decl? t f)))
            (is (true? (same-decl? t (mk-opaque on [] (c "Bool") (c "Bool.true")))))
            (is (:installed (import! (write! "opq" [t]))))
            (let [before (env-now)]
              (fails-closed (import! (write! "opq-false" [f])) before :resident-differs [(n "rvOpq")])
              (let [r (import! (write! "opq-again" [t]))]
                (is (:all-verified r) (pr-str r))
                (is (= [] (:added r)))
                (is (identical? before (env-now)) "an identical opaque re-import is a no-op")))))))))

(deftest ^:kernel a-digit-component-too-big-for-a-long-is-refused-not-thrown
  ;; from-string reads a digit-only component as a number: one too big for a
  ;; Long throws NumberFormatException. The gate answers false instead, and
  ;; import! reports the refusal.
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; the big-digit name was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            live @(kernel 'ansatz.core/ansatz-env)
            from (kernel 'ansatz.kernel.name/from-string)
            mk-str (kernel 'ansatz.kernel.name/mk-str)
            const (kernel 'ansatz.kernel.expr/const')
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            canonical? (kernel 'hive-ansatz.adapters.ansatz/canonical-name?)
            big (mk-str (from (str "rvBig" (System/nanoTime))) "99999999999999999999")
            s (str big)
            path (str (Files/createTempDirectory "import-big-digit" (make-array FileAttribute 0)) "/big.cbor")
            _ (ports/write-decls! codec path [(mk-thm big [] (const (from "True") []) (const (from "True.intro") []))])
            before @live
            r (try (persistence/import! env env codec path) (catch Throwable t {:threw (str t)}))]
        (is (false? (canonical? big)))
        (is (nil? (:threw r)) (pr-str r))
        (is (false? (:installed r)) (pr-str r))
        (is (= :name-not-canonical (get-in r [:refused s])) (pr-str r))
        (is (= [] (:added r)))
        (is (= [] (:skipped r)))
        (is (every? false? (vals (:results r))))
        (is (identical? before @live) "delta 0")))))

(deftest ^:kernel canonical-name-answers-false-for-a-name-whose-string-is-nil
  ;; (mkStr foo nil) cannot be built through Name/mkStr (it hashes the
  ;; string), but a Name is a plain Java object: one built around that guard
  ;; must read false, never throw.
  (let [canonical? (kernel 'hive-ansatz.adapters.ansatz/canonical-name?)
        from (kernel 'ansatz.kernel.name/from-string)]
    (if-not (and canonical? from)
      (println "SKIP: the ansatz kernel is not on the classpath; nil-component names were not measured")
      (let [name-class (Class/forName "ansatz.kernel.Name")
            ctor (doto (.getDeclaredConstructor name-class
                                                (into-array Class [Byte/TYPE Integer/TYPE name-class String Long/TYPE]))
                   (.setAccessible true))
            raw (fn [tag prefix s] (.newInstance ctor (object-array [(byte tag) (int 0) prefix s (long 0)])))
            str-tag (.getByte (.getField name-class "STR") nil)
            foo (from "foo")]
        (doseq [[label n] [["(mkStr foo nil)" (raw str-tag foo nil)]
                           ["nil prefix" (raw str-tag nil "x")]
                           ["nil prefix and string" (raw str-tag nil nil)]]]
          (is (false? (try (canonical? n) (catch Throwable t [:threw (str t)]))) label))
        (is (false? (try (canonical? nil) (catch Throwable t [:threw (str t)]))) "nil")
        (is (false? (try (canonical? (reify Object (toString [_] (throw (NullPointerException. "no string")))))
                         (catch Throwable t [:threw (str t)])))
            "a name whose printing throws reads false: (str n) is inside the try")))))

(deftest ^:kernel refs-of-a-projection-name-its-structure
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)]
    (if-not live-env
      (println "SKIP: the ansatz kernel is not on the classpath; proj refs were not measured")
      (let [env (live-env)
            _ (ports/present? env "Nat")
            from (kernel 'ansatz.kernel.name/from-string)
            const (kernel 'ansatz.kernel.expr/const')
            app (kernel 'ansatz.kernel.expr/app)
            proj (kernel 'ansatz.kernel.expr/proj)
            lit-nat (kernel 'ansatz.kernel.expr/lit-nat)
            mk-def (kernel 'ansatz.kernel.env/mk-def)
            st (str "RvSt" (System/nanoTime))
            _ (is (nil? (ports/define! env [(list 'ansatz.core/structure (symbol st) [] '(a Nat) '(b Nat))])))
            v (proj (from st) 0 (app (app (const (from (str st ".mk")) []) (lit-nat 1)) (lit-nat 2)))
            d (mk-def (from (str st "Use")) [] (const (from "Nat") []) v :hints {:regular 1})
            refs (set (ports/refs env d))]
        (is (contains? refs st) (pr-str refs))
        (is (contains? refs (str st ".mk")) (pr-str refs))))))

;; ============================================================================
;; Kernel: the verify probe cannot be squatted
;; ============================================================================

(def ^:private old-probe "_hive_ansatz_verify_probe_")

(deftest ^:kernel a-snapshot-may-not-ship-a-name-in-the-probe-namespace
  ;; kernel-verifies? re-checks a theorem under a probe name. A snapshot that
  ;; installs a decl there must not turn every later theorem import into a
  ;; false :not-verified (and export! would spread it): it is refused
  ;; :reserved-name, delta 0, and honest imports keep installing.
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; the reserved probe name was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            live @(kernel 'ansatz.core/ansatz-env)
            from (kernel 'ansatz.kernel.name/from-string)
            const (kernel 'ansatz.kernel.expr/const')
            sort' (kernel 'ansatz.kernel.expr/sort')
            zero @(kernel 'ansatz.kernel.level/zero)
            mk-def (kernel 'ansatz.kernel.env/mk-def)
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            lookup (kernel 'ansatz.kernel.env/lookup)
            c #(const (from %) [])
            sfx (System/nanoTime)
            dir (str (Files/createTempDirectory "import-probe" (make-array FileAttribute 0)))
            write! (fn [file decls]
                     (let [path (str dir "/" file ".cbor")]
                       (ports/write-decls! codec path decls)
                       path))
            import! #(persistence/import! env env codec %)
            probe-def (mk-def (from old-probe) [] (sort' zero) (c "True") :hints {:regular 1})
            honest #(mk-thm (from (str "rvHonest" sfx %)) [] (c "True") (c "True.intro"))
            refused-reserved (fn [r before names]
                               (is (false? (:installed r)) (pr-str r))
                               (is (false? (:all-verified r)) (pr-str r))
                               (is (= [] (:added r)) (pr-str r))
                               (is (= [] (:skipped r)) (pr-str r))
                               (is (every? false? (vals (:results r))) (pr-str r))
                               (doseq [nm names]
                                 (is (= :reserved-name (get-in r [:refused nm])) (pr-str r)))
                               (is (identical? before @live) "delta 0"))]
        (testing "the old fixed probe name alone is refused :reserved-name"
          (let [before @live]
            (refused-reserved (import! (write! "probe" [probe-def])) before [old-probe])
            (when (nil? (lookup before (from old-probe)))
              (is (nil? (lookup @live (from old-probe))) "the probe name stays absent"))))
        (testing "beside an honest theorem it is refused too, and names the true reason"
          (let [before @live]
            (refused-reserved (import! (write! "probe-mixed" [probe-def (honest "a")])) before [old-probe])))
        (testing "a deeper name in the probe namespace is refused"
          (let [n (str old-probe ".x" sfx)
                before @live]
            (refused-reserved (import! (write! "probe-deep" [(mk-thm (from n) [] (c "True") (c "True.intro"))]))
                              before [n])))
        (testing "after every attempt an honest theorem still installs and verifies"
          (let [h (honest "b")
                r (import! (write! "honest" [h]))]
            (is (true? (:installed r)) (pr-str r))
            (is (true? (:all-verified r)) (pr-str r))
            (is (true? (get-in r [:results (str "rvHonest" sfx "b")])) (pr-str r))))))))

(deftest ^:kernel an-env-holding-probe-namespace-names-still-verifies
  ;; A private env may hold anything (ports/add-decl! is unchecked). Decls
  ;; planted at reserved probe names must not make verification of honest
  ;; theorems read false: the probe is a Name the env does not hold, chosen
  ;; per call and confirmed absent by lookup.
  (let [live-env (kernel 'hive-ansatz.adapters.ansatz/live-env)
        cbor (kernel 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env cbor)
      (println "SKIP: the ansatz kernel is not on the classpath; probe squatting was not measured")
      (let [env (live-env)
            codec (cbor)
            _ (ports/present? env "Nat")
            from (kernel 'ansatz.kernel.name/from-string)
            const (kernel 'ansatz.kernel.expr/const')
            sort' (kernel 'ansatz.kernel.expr/sort')
            zero @(kernel 'ansatz.kernel.level/zero)
            mk-def (kernel 'ansatz.kernel.env/mk-def)
            mk-thm (kernel 'ansatz.kernel.env/mk-thm)
            lookup (kernel 'ansatz.kernel.env/lookup)
            all-constants (kernel 'ansatz.kernel.env/all-constants)
            c #(const (from %) [])
            prop (sort' zero)
            plant #(mk-def (from %) [] prop (c "True") :hints {:regular 1})
            planted [(plant old-probe) (plant (str old-probe ".p0")) (plant (str old-probe ".p1"))]
            sfx (System/nanoTime)
            dir (str (Files/createTempDirectory "import-probe-plant" (make-array FileAttribute 0)))
            ln (str "RvPl" sfx)
            _ (is (nil? (ports/define! env [(list 'ansatz.core/inductive (symbol ln) [] '(z) (list 's ['n (symbol ln)]))])))
            ln-path (str dir "/" ln ".cbor")
            ex (persistence/export! env env codec ln-path {:include #{ln}})
            hn (str "rvPlHonest" sfx)
            honest-path (str dir "/honest.cbor")
            _ (ports/write-decls! codec honest-path [(mk-thm (from hn) [] (c "True") (c "True.intro"))])
            {:keys [state ports]} (cold-kernel-ports (set (:names ex)) codec planted)]
        (is (every? #(some? (lookup @state (.name %))) planted) "the reserved names are held")
        (testing "an honest theorem installs and verifies"
          (let [before (count (all-constants @state))
                r (persistence/import! ports ports ports honest-path)]
            (is (true? (:installed r)) (pr-str r))
            (is (true? (:all-verified r)) (pr-str r))
            (is (true? (get-in r [:results hn])) (pr-str r))
            (is (= 1 (- (count (all-constants @state)) before)))))
        (testing "the recursive round trip installs and verifies"
          (let [decls (:decls (ports/read-decls codec ln-path))
                before (count (all-constants @state))
                r (persistence/import! ports ports ports ln-path)]
            (is (true? (:installed r)) (pr-str (dissoc r :results)))
            (is (true? (:all-verified r)) (pr-str (into {} (remove val) (:results r))))
            (is (= {} (:refused r)))
            (is (seq (:results r)))
            (is (every? true? (vals (:results r))))
            (is (= (count decls) (- (count (all-constants @state)) before)) "delta = decl count")))
        (testing "the probe name is retried when the env holds it, and fails closed when it always does"
          (let [fresh-var (kernel 'hive-ansatz.adapters.ansatz/fresh-probe-name)
                verifies? (kernel 'hive-ansatz.adapters.ansatz/kernel-verifies?)
                t (mk-thm (from (str "rvPlRetry" sfx)) [] (c "True") (c "True.intro"))
                taken (.name (first planted))]
            (is (some? fresh-var) "a per-call probe name generator exists")
            (when fresh-var
              (let [real @fresh-var
                    calls (atom 0)]
                (with-redefs-fn {fresh-var (fn [] (if (= 1 (swap! calls inc)) taken (real)))}
                  #(is (true? (verifies? @state t)) "a held name is skipped, a fresh one used"))
                (is (< 1 @calls))
                (with-redefs-fn {fresh-var (constantly taken)}
                  #(is (false? (verifies? @state t)) "no absent name: fail closed"))))))))))
