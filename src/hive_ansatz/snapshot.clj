(ns hive-ansatz.snapshot
  "Pure decisions of the proof-persistence pipeline: which overlay decls a
   snapshot selects, and what an import will add vs skip. One function =
   one decision; all effects live in hive-ansatz.persistence."
  (:require [clojure.string :as str]
            [malli.core :as m]
            [hive-ansatz.schema :as schema]))

(defn select
  "Filter `metas` by `spec` (keep only :include names when given, drop
   :exclude names) and sort by :name."
  [metas spec]
  (let [include (:include spec)
        exclude (or (:exclude spec) #{})]
    (->> metas
         (filter (fn [{:keys [name]}] (or (nil? include) (contains? include name))))
         (remove (fn [{:keys [name]}] (contains? exclude name)))
         (sort-by :name)
         vec)))

(m/=> select [:=> [:cat [:vector schema/DeclMeta] schema/SnapshotSpec]
              [:vector schema/DeclMeta]])

(defn- dotted-prefixes
  "Proper dotted prefixes of `n`: \"a.b.c\" -> (\"a\" \"a.b\")."
  [n]
  (let [parts (str/split n #"\.")]
    (map #(str/join "." (take % parts)) (range 1 (count parts)))))

(defn generated-of?
  "True when `n` is a constant the kernel generated for an included decl:
   its name is `<decl>.<suffix>` (f.eq_1, f.match_1, f.eq_def, f._sunfold)."
  [include n]
  (boolean (some include (dotted-prefixes n))))

(defn expand-spec
  "Close a spec's :include over the constants generated for each included
   decl, given `names` (every name the env overlay holds). A definition
   proven about in one JVM and imported in another needs them: its proof
   terms name them. No :include (everything is kept) or `:generated? false`
   leaves the spec untouched."
  [spec names]
  (let [include (:include spec)]
    (if (or (nil? include) (false? (:generated? spec)))
      spec
      (assoc spec :include (into include (filter #(generated-of? include %)) names)))))

(m/=> expand-spec [:=> [:cat schema/SnapshotSpec [:sequential :string]] schema/SnapshotSpec])

(defn missing-refs
  "The sorted distinct names in `refs` that `present?` (a set or predicate)
   does not resolve: what a failed re-verification was missing."
  [refs present?]
  (->> refs (remove (comp boolean present?)) distinct sort vec))

(m/=> missing-refs [:=> [:cat [:sequential :string] :any] [:vector :string]])

(defn theorem-names
  "Names of the metas that carry kernel-checkable proof terms."
  [metas]
  (->> metas (filter :theorem?) (mapv :name)))

(m/=> theorem-names [:=> [:cat [:vector schema/DeclMeta]] [:vector schema/DeclName]])

(defn import-plan
  "Partition `metas` into decls to :add (absent) vs :skip (already present),
   given `present?` — the set (or predicate) of names already in the env."
  [metas present?]
  {:add  (->> metas (remove (comp boolean present? :name)) (mapv :name))
   :skip (->> metas (filter (comp boolean present? :name)) (mapv :name))})

(m/=> import-plan [:=> [:cat [:vector schema/DeclMeta] :any] schema/ImportPlan])

(defn export-report
  [path metas]
  {:path path
   :count (count metas)
   :names (mapv :name metas)})

(m/=> export-report [:=> [:cat :string [:vector schema/DeclMeta]] schema/ExportReport])

(defn import-report
  "`missing` maps a failed theorem to the constants its proof names that
   the env lacks; it is reported only when non-empty."
  ([plan results] (import-report plan results {}))
  ([plan results missing]
   (cond-> {:added (:add plan)
            :skipped (:skip plan)
            :all-verified (every? val results)
            :results results}
     (seq missing) (assoc :missing missing)))
  ([plan results missing {:keys [installed refused]}]
   (cond-> (assoc (import-report plan results missing)
                  :installed installed
                  :refused refused)
     ;; a refusal adds nothing and skips nothing: the plan was computed from
     ;; printed names before the gate ran, so it may not stand in a refusal
     (not installed) (assoc :added [] :skipped [] :all-verified false))))

(m/=> import-report [:function
                     [:=> [:cat schema/ImportPlan schema/VerifyResults] schema/ImportReport]
                     [:=> [:cat schema/ImportPlan schema/VerifyResults
                           [:map-of :string [:vector :string]]]
                      schema/ImportReport]
                     [:=> [:cat schema/ImportPlan schema/VerifyResults
                           [:map-of :string [:vector :string]]
                           [:map [:installed :boolean]
                            [:refused [:map-of :string :keyword]]]]
                      schema/ImportReport]])
