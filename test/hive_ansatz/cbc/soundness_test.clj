(ns hive-ansatz.cbc.soundness-test
  "The CbC rule set, three ways.

   (a) the pure rule table, which needs no prover;
   (b) parity between that table and the kernel development: the same eight
       rules, the same theorem names, the same conclusions, and premises
       equal to theorem hypotheses as sets in both directions;
   (c) the kernel round trip (`^:kernel`): the development is replayed from
       source, and the committed `.cbor` certificate must hold exactly the
       development constants the eight theorems depend on, each equal to
       its kernel-checked source constant; its theorems re-verify on
       import; no axiom is reachable; every proved name is accounted for.

   (c) says so when ansatz is not on the classpath."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest testing is]]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness]))

;; ------------------------------------------------------------------
;; (a) the pure table
;; ------------------------------------------------------------------

(deftest the-eight-rules-are-present-in-order
  (testing "the CbC tutorial's eight rules, in its order"
    (is (= [:skip :assign :seq :case :loop :call :weaken :strengthen]
           rules/rule-ids))
    (is (= (set rules/rule-ids) (set (keys rules/rules))))))

(deftest every-rule-owes-its-own-premises
  (testing "each rule carries the premises CbC states for it"
    (is (= [:skip] (rules/premise-ids :skip)))
    (is (= [:assign :frame] (rules/premise-ids :assign)))
    (is (= [:sub-1 :sub-2] (rules/premise-ids :seq)))
    (is (= [:coverage :branch-1 :branch-2] (rules/premise-ids :case)))
    (is (= [:init :exit :inv :dec] (rules/premise-ids :loop)))
    (is (= [:pre :contract :post :frame] (rules/premise-ids :call)))
    (is (= [:weaken :sub] (rules/premise-ids :weaken)))
    (is (= [:sub :strengthen] (rules/premise-ids :strengthen)))))

(deftest the-loop-owes-termination
  (testing "the variant premise is a premise of the loop rule"
    (is (some #{:dec} (rules/premise-ids :loop))))
  (testing "the variant's lower bound is discharged by its Nat type, and said so"
    (is (= #{:bound} (set (keys (:abstracted (rules/rule :loop))))))
    (is (every? #(nil? (:abstracted (rules/rule %))) (remove #{:loop} rules/rule-ids)))))

(deftest the-table-claims-the-frame
  (testing "assign and call carry a frame premise, and no other rule does"
    (is (= #{:assign :call}
           (set (keep (fn [p] (when (= :frame (:id p)) (:rule p)))
                      (mapcat :premises (vals rules/rules)))))))
  (testing "the frame premises are the hypotheses the kernel quantifies"
    (is (= '(fr x) (:kernel (first (filter #(= :frame (:id %)) (:premises (rules/rule :assign)))))))
    (is (= '(forall [s (arrow Nat Nat)]
              (forall [y Nat] (arrow (Not (fr y)) (= Nat (eff s y) (s y)))))
           (:kernel (first (filter #(= :frame (:id %)) (:premises (rules/rule :call))))))))
  (testing "every conclusion and every sub-triple carries the frame fr"
    (doseq [r rules/rule-ids]
      (is (= 'fr (nth (:conclusion (rules/rule r)) 2)) (name r)))
    (doseq [p (mapcat :premises (vals rules/rules))
            :let [k (:kernel p)
                  v (if (= 'forall (first k)) (last k) k)]
            :when (= 'Valid (first v))]
      (is (= 'fr (nth v 2)) (pr-str (:rule p) (:id p)))))
  (testing "every theorem quantifies the frame as a predicate over variables"
    (doseq [r rules/rule-ids]
      (is (some #{['fr '(arrow Nat Prop)]}
                (partition 2 (:paramv (get soundness/statements r))))
          (name r)))))

(deftest the-table-is-well-formed
  (is (true? (rules/well-formed?)))
  (testing "an unknown tag is refused, not defaulted"
    (is (= {:reason :no-rule :tag :while} (rules/unknown-rule->reason :while)))
    (is (nil? (rules/unknown-rule->reason :skip)))))

(deftest every-rule-has-a-theorem-name
  (is (= (into {} (map (juxt identity rules/theorem-name)) rules/rule-ids)
         (rules/theorem-names)))
  (is (every? #(str/starts-with? (str %) "hs-cbc-") (vals (rules/theorem-names)))))

;; ------------------------------------------------------------------
;; (b) parity with the kernel development
;; ------------------------------------------------------------------

(defn- theorem-names-in-development
  "Theorem names the development proves."
  []
  (into #{} (keep (fn [f] (when (and (seq? f) (= 'a/theorem (first f))) (second f))))
        (soundness/all-theorem-forms)))

(deftest parity-table-and-theorems
  (testing "the theorems proved are exactly the table's theorem names"
    (is (= (set (vals (rules/theorem-names)))
           (theorem-names-in-development)))))

(deftest parity-conclusions
  (testing "each rule's conclusion is its theorem's statement"
    (doseq [r rules/rule-ids]
      (is (= (:conclusion (rules/rule r)) (:prop (get soundness/statements r)))
          (name r)))))

(defn- theorem-hypotheses
  "The hypothesis types the theorem for `rule` quantifies, as a multiset of
   printed forms."
  ([rule] (soundness/hypotheses rule))
  ([statements rule] (soundness/hypotheses statements rule)))

(defn- table-premises
  "The premise forms the rule table lists for `rule`, as a multiset."
  [rule]
  (->> (:premises (rules/rule rule)) (map (comp pr-str :kernel)) frequencies))

(deftest parity-premises-are-the-ones-quantified
  (doseq [r rules/rule-ids
          :let [hyps (theorem-hypotheses r)
                table (table-premises r)]]
    (testing (str (name r) ": every hypothesis of the theorem is a table premise")
      (is (empty? (remove (set (keys table)) (keys hyps)))
          (pr-str (remove (set (keys table)) (keys hyps)))))
    (testing (str (name r) ": every table premise is a hypothesis of the theorem")
      (is (empty? (remove (set (keys hyps)) (keys table)))
          (pr-str (remove (set (keys hyps)) (keys table)))))
    (testing (str (name r) ": with the same multiplicity")
      (is (= table hyps)))))

(deftest parity-detects-an-extra-hypothesis
  (testing "a binder added to a theorem is seen as a hypothesis the table lacks"
    (let [widened (update-in soundness/statements [:case :paramv] into
                             ['hg1 '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop g1 s)))])]
      (is (= (table-premises :case) (theorem-hypotheses :case)))
      (is (not= (table-premises :case) (theorem-hypotheses widened :case))))))

;; ------------------------------------------------------------------
;; (c) the kernel round trip
;; ------------------------------------------------------------------

(defn- adapter [sym]
  (try (requiring-resolve sym) (catch Throwable _ nil)))

(defn generated-theorem-names
  "Theorem names the kernel generates for the declared inductives and
   definitions: per constructor `sizeOf_spec`, and `inj`/`injEq` when it has
   fields; per definition its equation lemmas `eq_1` and `eq_def`."
  []
  (let [{:keys [inductives definitions]} (soundness/declared)]
    (into #{}
          (concat
           (for [[ind ctors] inductives
                 [c nfields] ctors
                 suffix (cond-> ["sizeOf_spec"] (pos? nfields) (into ["inj" "injEq"]))]
             (str ind "." c "." suffix))
           (for [d definitions suffix ["eq_1" "eq_def"]]
             (str d "." suffix))))))

(deftest ^:kernel the-certificate-is-the-kernel-checked-source
  (let [run-all! (adapter 'hive-ansatz.cbc.driver/run-all!)
        live-env (adapter 'hive-ansatz.adapters.ansatz/live-env)
        codec-fn (adapter 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and run-all! live-env codec-fn)
      (println "SKIP: the ansatz kernel is not on the classpath; the certificate was not checked")
      (let [lookup (adapter 'hive-ansatz.cbc.driver/lookup)
            closure (adapter 'hive-ansatz.cbc.driver/dependency-closure)
            development-closure (adapter 'hive-ansatz.cbc.driver/development-closure)
            axioms-in (adapter 'hive-ansatz.cbc.driver/axioms-in)
            same-constant? (adapter 'hive-ansatz.cbc.driver/same-constant?)
            rechecks? (adapter 'hive-ansatz.cbc.driver/rechecks?)
            refs (adapter 'hive-ansatz.cbc.driver/refs)
            read-decls (adapter 'hive-ansatz.ports/read-decls)
            import! (adapter 'hive-ansatz.persistence/import!)
            run (run-all!)
            path (.getPath (io/resource "hive_ansatz/cbc/rules_soundness.cbor"))
            env (live-env)
            codec (codec-fn)
            decls (:decls (read-decls codec path))
            by-name (into {} (map (fn [d] [(str (.name d)) d])) decls)
            eight (set (map str (vals (rules/theorem-names))))
            theorem? (fn [d] (= 2 (int (.tag d))))
            proved (into #{} (comp (filter theorem?) (map #(str (.name %)))) decls)]
        (testing "the development replays from source and the kernel accepts every form"
          (is (:ok? run) (pr-str (remove :ok? (:forms run)))))
        (testing "the certificate holds exactly the development constants the eight theorems depend on"
          (let [expected (development-closure (:added run))]
            (is (= expected (set (keys by-name)))
                (pr-str {:missing (sort (remove (set (keys by-name)) expected))
                         :extra (sort (remove expected (keys by-name)))}))))
        (testing "the eight theorem types in the certificate are the live ones"
          (doseq [n eight]
            (is (some? (by-name n)) n)
            (is (= (some-> (lookup n) .type) (some-> (by-name n) .type)) n)))
        (testing "every certificate constant equals the kernel-checked source constant"
          (doseq [[n d] by-name]
            (is (same-constant? (lookup n) d) n)))
        (testing "every certificate constant with a value re-checks in the kernel"
          (doseq [[n d] by-name :when (some? (.value d))]
            (is (rechecks? d) n)))
        (testing "importing the certificate re-verifies every theorem in it, none missing"
          (let [report (import! env env codec path)]
            (is (nil? (:missing report)) (pr-str (:missing report)))
            (is (= proved (set (keys (:results report)))))
            (is (empty? (remove val (:results report)))
                (pr-str (remove val (:results report))))))
        (testing "no axiom: none in the certificate, none reachable from the eight theorems"
          (is (not-any? #(zero? (int (.tag %))) decls))
          (is (empty? (axioms-in (closure eight)))
              (pr-str (axioms-in (closure eight)))))
        (testing "no theorem smuggled: every proved name is a rule theorem, a used helper or kernel-generated"
          (let [helpers (set (map str soundness/helper-names))
                generated (generated-theorem-names)]
            (is (every? proved eight) (pr-str (remove proved eight)))
            (is (empty? (remove (into (into eight helpers) generated) proved))
                (pr-str (sort (remove (into (into eight helpers) generated) proved))))
            (doseq [h helpers]
              (is (some (fn [[n d]] (and (not= n h) (theorem? d) (contains? (set (refs d)) h)))
                        by-name)
                  (str h " is used by no proof in the certificate")))))))))

(defn- a-sorry-theorem
  "A theorem whose proof is `(sorry)`: the kernel accepts it and its
   dependency closure holds `sorryAx`."
  []
  '(a/theorem hs-sorry [P (arrow (arrow Nat Nat) Prop)]
     (forall [s (arrow Nat Nat)] (P s))
     (sorry)))

(deftest ^:kernel certify-refuses-a-sorry-proof
  (let [certify! (adapter 'hive-ansatz.cbc.certificate/certify!)
        live-ports (adapter 'hive-ansatz.cbc.certificate/live-ports)
        run-all! (adapter 'hive-ansatz.cbc.driver/run-all!)
        available? (and certify! live-ports run-all!)]
    (if-not available?
      (println "SKIP: the ansatz kernel is not on the classpath; the sorry refusal was not checked")
      (let [file (io/file "target" "n1-sorry.cbor")
            sorry (a-sorry-theorem)]
        (io/delete-file file true)
        (testing "run-all! does not report ok, and names the theorem and its axiom"
          (let [run (run-all! [sorry])]
            (is (not (:ok? run)) "a sorry theorem leaves the run not ok")
            (is (= #{"sorryAx"} (get (:axioms run) "hs-sorry")) (pr-str (:axioms run)))))
        (testing "certify! refuses the sorry proof, naming the theorem and its axiom"
          (is (some? (certify! (live-ports) (.getPath file)))
              "the honest development certifies")
          (let [bytes (java.nio.file.Files/readAllBytes (.toPath file))
                ex (try (certify! (live-ports) (.getPath file) [sorry]) nil
                        (catch clojure.lang.ExceptionInfo e e))]
            (is (instance? clojure.lang.ExceptionInfo ex) (pr-str ex))
            (is (str/includes? (pr-str (ex-data ex)) "hs-sorry"))
            (is (str/includes? (pr-str (ex-data ex)) "sorryAx"))
            (testing "and leaves the certificate bytes unchanged"
              (is (java.util.Arrays/equals
                   bytes (java.nio.file.Files/readAllBytes (.toPath file)))))))))))

(deftest ^:kernel the-frame-conjunct-bites
  (let [run-all! (adapter 'hive-ansatz.cbc.driver/run-all!)]
    (if-not run-all!
      (println "SKIP: the ansatz kernel is not on the classpath; the frame was not checked")
      (testing "under the empty frame, x := 1 is provably not Valid: the frame is not vacuous"
        (let [run (run-all!
                   ['(a/theorem hs-cbc-frame-bites []
                       (Not (Valid (Stmt.sassign 0 (fn [s :- (arrow Nat Nat)] 1))
                                   (fn [y :- Nat] False)
                                   (fn [s :- (arrow Nat Nat)] True)
                                   (fn [s :- (arrow Nat Nat)] True)))
                       (intro hv)
                       (rcases (hv (fn [y :- Nat] 0) True.intro) [t [e [q k]]])
                       (cases e)
                       (have h10 (= Nat 1 0)) (exact (k 0 (fn [hf :- False] hf)))
                       (exact (Nat.noConfusion h10)))])]
          (is (:ok? run) (pr-str (remove :ok? (:forms run)))))))))
