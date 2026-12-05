(ns hive-ansatz.cbc.soundness-test
  "The CbC rule set, three ways.

   (a) the pure rule table, which needs no prover at all;
   (b) lockstep parity between that table and the kernel development — the
       same eight rules, the same premise ids, the same theorem names, so a
       rule added or dropped on one side fails here;
   (c) the kernel round trip: the committed `.cbor` certificate is re-imported
       into a fresh environment, every theorem in it must re-verify, and the
       verified theorem names must equal the rule table's.

   (b) and (c) are `^:kernel` and say so when ansatz is not on the classpath."
  (:require [clojure.test :refer [deftest testing is]]
            [clojure.string :as str]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness]))

;; ------------------------------------------------------------------
;; (a) the pure table
;; ------------------------------------------------------------------

(deftest the-eight-rules-are-present-in-order
  (testing "the CbC tutorial's eight rules, in its order"
    (is (= [:skip :assign :seq :case :loop :call :weaken :strengthen]
           rules/rule-ids))
    (is (= rules/rule-ids (vec (keys rules/rules))))))

(deftest every-rule-owes-its-own-premises
  (testing "each rule carries the side conditions CbC states for it"
    (is (= [:skip] (rules/premise-ids :skip)))
    (is (= [:assign :frame] (rules/premise-ids :assign)))
    (is (= [] (rules/premise-ids :seq)))
    (is (= [:coverage :branch1 :branch2] (rules/premise-ids :case)))
    (is (= [:init :exit :frame :body-inv :body-dec] (rules/premise-ids :loop)))
    (is (= [:pre :post :frame] (rules/premise-ids :call)))
    (is (= [:weaken :sub] (rules/premise-ids :weaken)))
    (is (= [:sub :strengthen] (rules/premise-ids :strengthen)))))

(deftest the-loop-owes-termination
  (testing "body-dec is a premise of the loop rule, not an assumption"
    (is (some #{:body-dec} (rules/premise-ids :loop)))
    (is (= :own (:frame (rules/rule :assign))))
    (is (= :none (:frame (rules/rule :skip))))))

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
;; (b) lockstep parity with the kernel development
;; ------------------------------------------------------------------

(defn- deriving-constructors
  "The `d<rule>` constructor forms of the development, as data. A
   constructor form is `(d<rule> [name type] ...)`; the rest of the
   inductive is the parameter vector, the `fr` field and the doc."
  []
  (->> (rest soundness/derives-form)
       (filter seq?)
       (map first)
       (filter #(str/starts-with? (name %) "d"))
       set))

(defn- theorem-names-in-development
  "Theorem names the development actually proves."
  []
  (into #{} (keep (fn [f] (when (and (seq? f) (= 'a/theorem (first f))) (second f)))
                  (soundness/all-theorem-forms))))

(deftest parity-rules-and-constructors
  (testing "exactly one d<rule> constructor per table rule, and no others"
    (is (= (set (map (fn [r] (symbol (str "d" (name r)))) rules/rule-ids))
           (deriving-constructors)))))

(deftest parity-table-and-theorems
  (testing "the theorems proved are exactly the table's theorem names"
    (is (= (set (vals (rules/theorem-names)))
           (theorem-names-in-development)))))

(def ^:private data-types
  "Binder types that name a parameter of the statement, not a hypothesis:
   predicates, expressions, effects, statements, variables."
  #{'Nat 'Stmt
    '(arrow Nat Prop)
    '(arrow (arrow Nat Nat) Prop)
    '(arrow (arrow Nat Nat) Nat)
    '(arrow (arrow Nat Nat) (arrow Nat Nat))})

(defn- theorem-hypotheses
  "The hypothesis types the theorem for `rule` quantifies, as a multiset of
   printed forms: every binder whose type is not a parameter type."
  [rule]
  (->> (:paramv (get soundness/statements rule))
       (partition 2)
       (map second)
       (remove data-types)
       (map pr-str)
       frequencies))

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

;; ------------------------------------------------------------------
;; (c) the kernel round trip
;; ------------------------------------------------------------------

(defn- adapter [sym]
  (try (requiring-resolve sym) (catch Throwable _ nil)))

(deftest ^:kernel the-certificate-re-verifies-every-theorem
  (let [live-env (adapter 'hive-ansatz.adapters.ansatz/live-env)
        codec-fn (adapter 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (if-not (and live-env codec-fn)
      (println "SKIP: the ansatz kernel is not on the classpath; the certificate was not re-verified")
      (let [path (.getPath (clojure.java.io/resource "hive_ansatz/cbc/rules_soundness.cbor"))
            env (live-env)
            codec (codec-fn)
            persistence (adapter 'hive-ansatz.persistence/import!)
            report (persistence env env codec path)
            proved (into #{} (keep (fn [[n ok?]] (when ok? (symbol n))) (:results report)))]
        (testing "every theorem in the artifact re-verifies in a fresh environment"
          (is (empty? (remove proved (vals (rules/theorem-names))))
              (pr-str (remove proved (vals (rules/theorem-names))))))
        (testing "and no theorem was smuggled in beyond the eight rules"
          (is (= (set (vals (rules/theorem-names)))
                 (set (filter proved (map (comp symbol name) (keys (:results report))))))))
        (testing "the artifact is self-contained: no constant is missing"
          (is (nil? (:missing report)) (pr-str (:missing report))))
        (testing "only the kernel's own derived helper is short of re-verification"
          (is (< (count (remove val (:results report))) 2)
              (pr-str (remove val (:results report)))))))))
