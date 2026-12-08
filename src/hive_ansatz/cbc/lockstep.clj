(ns hive-ansatz.cbc.lockstep
  "The lockstep between this repository's rule table (`hive-ansatz.cbc.rules`)
   and hive-domain's `hive-domain.examples.refine/rule-premises`.

   hive-ansatz cannot load hive-domain's examples, so hive-domain exports its
   table as a pinned EDN snapshot with the sha256 of its canonical form, and
   both repositories carry the same file: hive-domain's test fails when its
   live table no longer hashes to the snapshot, and `problems` checks the
   snapshot against the rule table and the soundness theorems.

   `premise-map` names, for every rule, what each hive-domain premise id is
   here: a premise id of the table, or `{:abstracted id}` when the kernel
   model discharges it without a hypothesis (the rule's `:abstracted`).
   `kernel-only` lists the premises of the table hive-domain states no row
   for (the call's contract; the `:frame` of assign and call, which
   hive-domain enforces as an `:outside-frame` refusal instead), and `domain-only-rules` the hive-domain tags that have no rule here.
   `problems` answers every way the three disagree; empty is the lockstep.
   Nothing here requires ansatz."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness])
  (:import (java.security MessageDigest)))

(def snapshot-resource
  "Classpath path of the pinned hive-domain snapshot."
  "hive_ansatz/cbc/hive_domain_rule_premises.edn")

(def snapshot-of
  "The var the snapshot is taken of."
  'hive-domain.examples.refine/rule-premises)

(def domain-only-rules
  "hive-domain tags with no rule here, each with why. Such a tag must state
   no premise."
  {:hole "a hole is unfinished work and states no premise; no theorem is owed"})

(def premise-map
  "Rule id -> hive-domain premise id -> the premise id of this table, or
   `{:abstracted id}` for a premise the rule lists under `:abstracted`."
  {:skip {:skip :skip}
   :assign {:assign :assign}
   :seq {:sub-1 :sub-1 :sub-2 :sub-2}
   :case {:coverage :coverage :branch-1 :branch-1 :branch-2 :branch-2}
   :loop {:init :init :exit :exit :bound {:abstracted :bound} :inv :inv :dec :dec}
   :call {:pre :pre :post :post}
   :weaken {:weaken :weaken :sub :sub}
   :strengthen {:strengthen :strengthen :sub :sub}})

(def kernel-only
  "Rule id -> premise ids of this table hive-domain states no row for, each
   with what stands for it on the hive-domain side."
  {:assign {:frame "the assigned variable is in the frame: hive-domain states no premise row for it but refuses the assignment (:outside-frame, frame-refusals in hive-domain.examples.refine); the kernel frame fr : Nat -> Prop is a predicate, of which hive-domain's finite keyword set is one (membership)"}
   :call {:contract "the op's contract (pre implies post after its effect), which hive-domain takes from the call's contracts map, not from a premise row"
          :frame "the op's effect changes no variable outside the frame: hive-domain states no premise row for it but refuses a call whose effect writes outside the frame (:outside-frame, frame-refusals in hive-domain.examples.refine); hive-domain's finite keyword set is one frame predicate (membership)"}})

;; ---------------------------------------------------------------- hashing

(defn- canonical
  "`x` with every set and map in one order, so equal tables print equal: a
   set becomes a vector sorted by printed form, a map a map sorted by the
   printed form of its keys."
  [x]
  (cond
    (map? x) (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                   (map (fn [[k v]] [(canonical k) (canonical v)]))
                   x)
    (set? x) (vec (sort-by pr-str (map canonical x)))
    (vector? x) (mapv canonical x)
    (seq? x) (apply list (map canonical x))
    :else x))

(defn canonical-string
  "The printed canonical form of `table`: the bytes its hash is taken over."
  [table]
  (binding [*print-namespace-maps* false
            *print-length* nil
            *print-level* nil
            *print-meta* false]
    (pr-str (canonical table))))

(defn table-sha256
  "Lower-case hex sha256 of the UTF-8 bytes of `table`'s canonical string."
  [table]
  (let [d (.digest (MessageDigest/getInstance "SHA-256")
                   (.getBytes ^String (canonical-string table) "UTF-8"))]
    (apply str (map #(format "%02x" (bit-and % 0xff)) d))))

;; ---------------------------------------------------------------- snapshot

(defn read-snapshot
  "The snapshot at classpath `path` (default `snapshot-resource`), or nil
   when it is absent."
  ([] (read-snapshot snapshot-resource))
  ([path]
   (when-let [r (io/resource path)]
     (edn/read-string (slurp r)))))

;; ---------------------------------------------------------------- checks

(defn- sub-triple?
  "Whether a kernel premise form is a sub-triple: a `Valid` triple, possibly
   under a `forall` (the loop's variant premise)."
  [form]
  (and (seq? form)
       (or (= 'Valid (first form))
           (and (= 'forall (first form)) (sub-triple? (last form))))))

(defn- hash-problems
  [{:snapshot/keys [of sha256 table] :as snapshot}]
  (if (nil? snapshot)
    [{:problem :no-snapshot :resource snapshot-resource}]
    (cond-> []
      (not= snapshot-of of)
      (conj {:problem :snapshot-of :expected snapshot-of :actual of})
      (not= sha256 (table-sha256 table))
      (conj {:problem :snapshot-hash :pinned sha256 :actual (table-sha256 table)}))))

(defn- rule-cover-problems
  [{:keys [premise-map domain-only-rules]} table]
  (let [domain (set (keys table))
        here (set rules/rule-ids)]
    (concat
     (for [t (sort (remove (into here (keys domain-only-rules)) domain))]
       {:problem :domain-rule-unmapped :rule t})
     (for [t (sort (remove domain here))]
       {:problem :rule-not-in-domain :rule t})
     (for [t (sort (keys domain-only-rules))
           :when (seq (get table t))]
       {:problem :domain-only-rule-states-premises :rule t :rows (get table t)})
     (for [t (sort (remove (set (keys premise-map)) here))]
       {:problem :rule-without-premise-map :rule t}))))

(defn- premise-problems-for
  "Every way rule `rule`'s rows in the hive-domain `table` fail to map onto
   the premises of this table under `mapping`."
  [mapping table rule]
  (let [rows (get table rule)
        domain-ids (mapv :premise rows)
        m (get-in mapping [:premise-map rule])
        r (rules/rule rule)
        kernel-ids (set (rules/premise-ids rule))
        abstracted (set (keys (:abstracted r)))
        extra (set (keys (get-in mapping [:kernel-only rule])))
        direct (remove map? (vals m))
        by-id (into {} (map (juxt :id identity)) (:premises r))]
    (concat
     (when-not (apply distinct? ::none domain-ids)
       [{:problem :domain-premise-duplicated :rule rule :premises domain-ids}])
     (for [id domain-ids :when (not (contains? m id))]
       {:problem :domain-premise-unmapped :rule rule :premise id})
     (for [id (sort (keys m)) :when (not (some #{id} domain-ids))]
       {:problem :mapped-premise-not-in-domain :rule rule :premise id})
     (for [[d t] (sort-by key m) :when (and (not (map? t)) (not (contains? kernel-ids t)))]
       {:problem :maps-to-unknown-premise :rule rule :premise d :target t})
     (for [[d t] (sort-by key m) :when (and (map? t) (not (contains? abstracted (:abstracted t))))]
       {:problem :abstraction-undeclared :rule rule :premise d :target t})
     (when-not (apply distinct? ::none direct)
       [{:problem :mapping-not-injective :rule rule :targets (vec direct)}])
     (for [k (sort (remove (into (set direct) extra) kernel-ids))]
       {:problem :kernel-premise-unaccounted :rule rule :premise k})
     (for [k (sort extra) :when (or (not (contains? kernel-ids k)) (some #{k} direct))]
       {:problem :kernel-only-inconsistent :rule rule :premise k})
     (for [a (sort abstracted)
           :when (not (some #(= {:abstracted a} (get m (:premise %))) rows))]
       {:problem :abstraction-without-domain-premise :rule rule :premise a})
     (for [{:keys [premise relation]} rows
           :let [t (get m premise)
                 p (when (keyword? t) (by-id t))]
           :when (and p (not= (= :sub relation) (sub-triple? (:kernel p))))]
       {:problem :relation-mismatch :rule rule :premise premise :relation relation
        :kernel (:kernel p)}))))

(defn snapshot-hypotheses
  "The hypotheses the snapshot's premises of `rule` stand for under
   `mapping`, as a multiset of printed kernel forms: each mapped premise's
   kernel form, plus the rule's kernel-only premises. An abstracted or
   unmapped premise stands for no hypothesis."
  [mapping table rule]
  (let [m (get-in mapping [:premise-map rule])
        by-id (into {} (map (juxt :id identity)) (:premises (rules/rule rule)))
        ids (concat (keep #(let [t (get m (:premise %))] (when (keyword? t) t)) (get table rule))
                    (keys (get-in mapping [:kernel-only rule])))]
    (frequencies (keep #(some-> (by-id %) :kernel pr-str) ids))))

(defn- hypothesis-problems
  [mapping table hypotheses]
  (for [r rules/rule-ids
        :when (contains? table r)
        :let [from-snapshot (snapshot-hypotheses mapping table r)
              theorem (get hypotheses r)]
        :when (not= from-snapshot theorem)]
    {:problem :snapshot-premises-not-hypotheses :rule r
     :snapshot from-snapshot :theorem theorem}))

(defn theorem-hypotheses
  "Rule id -> the hypotheses its soundness theorem quantifies, as a multiset
   of printed forms (see `soundness/hypotheses`)."
  ([] (theorem-hypotheses soundness/statements))
  ([statements]
   (into {} (map (fn [r] [r (soundness/hypotheses statements r)])) rules/rule-ids)))

(def mapping
  "The id mapping `problems` checks by default."
  {:premise-map premise-map
   :kernel-only kernel-only
   :domain-only-rules domain-only-rules})

(defn problems
  "Every disagreement between `snapshot`, the rule table and the theorems'
   `hypotheses` (rule id -> multiset of printed hypothesis types, default the
   live theorems') under `mapping` (default `mapping`); empty when the three
   are held together. A missing snapshot or a hash that does not match its
   table answers only that."
  ([snapshot] (problems snapshot (theorem-hypotheses)))
  ([snapshot hypotheses] (problems snapshot hypotheses mapping))
  ([snapshot hypotheses mapping]
   (let [hp (hash-problems snapshot)]
     (if (some #{:no-snapshot :snapshot-hash} (map :problem hp))
       hp
       (let [table (:snapshot/table snapshot)]
         (vec (concat hp
                      (rule-cover-problems mapping table)
                      (mapcat #(premise-problems-for mapping table %)
                              (filter #(contains? table %) rules/rule-ids))
                      (hypothesis-problems mapping table hypotheses))))))))
