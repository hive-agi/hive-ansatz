(ns hive-ansatz.cbc.lockstep-test
  "The pinned hive-domain snapshot, the rule table and the soundness
   theorems are held together; each way they can drift apart is caught."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-ansatz.cbc.lockstep :as ls]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness]))

(def snapshot (ls/read-snapshot))

(defn- rehash
  "`snap` with its table changed by `f` and its hash recomputed, the way a
   regenerated snapshot of a changed hive-domain table looks."
  [snap f & args]
  (let [t (apply f (:snapshot/table snap) args)]
    (assoc snap :snapshot/table t :snapshot/sha256 (ls/table-sha256 t))))

(defn- kinds [ps] (set (map :problem ps)))

(deftest the-snapshot-is-held
  (is (some? snapshot) (str ls/snapshot-resource " is not on the classpath"))
  (is (= [] (ls/problems snapshot)) (pr-str (ls/problems snapshot))))

(deftest the-snapshot-hash-is-its-table
  (testing "the pinned hash is the hash of the pinned table"
    (is (= (:snapshot/sha256 snapshot) (ls/table-sha256 (:snapshot/table snapshot)))))
  (testing "an edit of the table without a new hash is refused, and only that is reported"
    (let [ps (ls/problems (assoc-in snapshot [:snapshot/table :loop 2 :premise] :bounded))]
      (is (= #{:snapshot-hash} (kinds ps)) (pr-str ps))))
  (testing "a missing snapshot is reported, not passed"
    (is (= #{:no-snapshot} (kinds (ls/problems nil)))))
  (testing "a snapshot of another var is refused"
    (is (contains? (kinds (ls/problems (assoc snapshot :snapshot/of 'x/y))) :snapshot-of))))

(deftest the-hash-is-canonical
  (testing "a set's iteration order does not move the hash"
    (is (= (ls/table-sha256 {:a #{:P :G :I}}) (ls/table-sha256 {:a (into #{} [:I :G :P])}))))
  (testing "the snapshot read back from its print hashes the same"
    (let [t (:snapshot/table snapshot)]
      (is (= (ls/table-sha256 t) (ls/table-sha256 (edn/read-string (pr-str t))))))))

(deftest every-mapping-is-accounted-for
  (testing "every rule has a premise map, and every hive-domain tag is a rule or domain-only"
    (is (= (set rules/rule-ids) (set (keys ls/premise-map))))
    (is (= (set (keys (:snapshot/table snapshot)))
           (into (set rules/rule-ids) (keys ls/domain-only-rules)))))
  (testing "the loop's :bound is the one abstracted premise, as the rule table says"
    (is (= {:abstracted :bound} (get-in ls/premise-map [:loop :bound])))
    (is (= #{:bound} (set (keys (:abstracted (rules/rule :loop)))))))
  (testing "the call's contract and the frame of assign and call are the premises hive-domain has no row for"
    (is (= {:assign #{:frame} :call #{:contract :frame}}
           (update-vals ls/kernel-only (comp set keys)))))
  (testing "the frame premises are kernel-only, not mapped from a hive-domain row"
    (is (not-any? #(= :frame %) (mapcat vals (vals ls/premise-map))))
    (is (not-any? #(= :frame (:premise %)) (mapcat val (:snapshot/table snapshot))))))

(deftest a-dropped-frame-declaration-is-caught
  (let [hyps (ls/theorem-hypotheses)
        with (fn [path v] (kinds (ls/problems snapshot hyps (assoc-in ls/mapping path v))))]
    (testing "the assign frame no longer declared kernel-only"
      (is (contains? (with [:kernel-only :assign] {}) :kernel-premise-unaccounted)))
    (testing "the call frame no longer declared kernel-only"
      (is (contains? (with [:kernel-only :call] {:contract "x"}) :kernel-premise-unaccounted)))))

(deftest drifts-are-caught
  (doseq [[label snap expected]
          [["a premise renamed in hive-domain"
            (rehash snapshot assoc-in [:loop 3 :premise] :body-inv) :domain-premise-unmapped]
           ["a premise row dropped in hive-domain"
            (rehash snapshot update :case (comp vec butlast)) :mapped-premise-not-in-domain]
           ["the abstracted :bound row dropped in hive-domain"
            (rehash snapshot update :loop #(vec (concat (take 2 %) (drop 3 %))))
            :abstraction-without-domain-premise]
           ["a premise added in hive-domain"
            (rehash snapshot update :skip conj {:premise :frame :relation :implies
                                                :antecedent #{:P} :consequent #{:Q}})
            :domain-premise-unmapped]
           ["a rule added in hive-domain"
            (rehash snapshot assoc :while []) :domain-rule-unmapped]
           ["a rule removed in hive-domain"
            (rehash snapshot dissoc :call) :rule-not-in-domain]
           ["the hole states a premise"
            (rehash snapshot assoc :hole [{:premise :x :relation :implies
                                           :antecedent #{:P} :consequent #{:Q}}])
            :domain-only-rule-states-premises]
           ["a sub-triple turned into an implication"
            (rehash snapshot assoc-in [:seq 0 :relation] :implies) :relation-mismatch]
           ["an implication turned into a sub-triple"
            (rehash snapshot assoc-in [:loop 0 :relation] :sub) :relation-mismatch]
           ["a duplicated hive-domain premise id"
            (rehash snapshot assoc-in [:case 2 :premise] :branch-1) :domain-premise-duplicated]]]
    (let [ps (ls/problems snap)]
      (is (contains? (kinds ps) expected) (str label ": " (pr-str ps))))))

(deftest a-mapping-drift-is-caught
  (let [hyps (ls/theorem-hypotheses)
        with (fn [path v] (kinds (ls/problems snapshot hyps (assoc-in ls/mapping path v))))]
    (testing "a premise mapped to an id the table does not have"
      (is (contains? (with [:premise-map :seq :sub-2] :sub-3) :maps-to-unknown-premise)))
    (testing "two hive-domain premises mapped to one"
      (is (contains? (with [:premise-map :case :branch-2] :branch-1) :mapping-not-injective)))
    (testing "an abstraction the rule does not declare"
      (is (contains? (with [:premise-map :loop :dec] {:abstracted :dec}) :abstraction-undeclared)))
    (testing "the contract no longer declared kernel-only"
      (is (contains? (with [:kernel-only] {}) :kernel-premise-unaccounted)))
    (testing "a kernel-only premise that is also mapped"
      (is (contains? (with [:kernel-only :seq] {:sub-1 "x"}) :kernel-only-inconsistent)))
    (testing "the hole no longer declared domain-only"
      (is (contains? (with [:domain-only-rules] {}) :domain-rule-unmapped)))))

(deftest a-theorem-drift-is-caught
  (testing "a hypothesis added to a theorem is a premise the snapshot does not account for"
    (let [widened (update-in soundness/statements [:case :paramv] into
                             ['hg1 '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop g1 s)))])
          ps (ls/problems snapshot (ls/theorem-hypotheses widened))]
      (is (= #{:snapshot-premises-not-hypotheses} (kinds ps)) (pr-str ps))
      (is (= [:case] (map :rule ps)))))
  (testing "a hypothesis removed from a theorem is caught as well"
    (let [narrowed (update-in soundness/statements [:call :paramv] #(vec (drop-last 2 %)))
          ps (ls/problems snapshot (ls/theorem-hypotheses narrowed))]
      (is (= [:call] (map :rule ps)) (pr-str ps)))))
