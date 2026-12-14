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
  (verify [_ d] (and (not (:bad? d)) (every? #(contains? @names %) (:refs d))))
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
