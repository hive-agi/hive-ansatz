(ns hive-ansatz.cbc.driver
  "Replays the CbC soundness development in the live Ansatz kernel and
   inspects what it admitted.

   `run-all!` evaluates `semantics-forms`, `lemma-forms` and the eight
   theorem forms, in that order, with `eval` in the lifted namespace. Each
   `a/inductive`, `a/defn` and `a/theorem` form is admitted only after the
   kernel checks it, and a form that fails throws, so a row with `:ok? true`
   is a declaration the kernel accepted. `dependency-closure` walks kernel
   names to every constant their types and values mention."
  (:require [ansatz.core :as a]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as ex]
            [ansatz.kernel.name :as nm]
            [clojure.set :as set]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness])
  (:import [ansatz.kernel ConstantInfo]))

(def lifted-ns "hive-ansatz.cbc.lifted")

(defn- attempt [n form]
  (binding [*ns* n]
    (try (eval form) {:ok? true}
         (catch Throwable t {:ok? false :message (ex-message t)}))))

(defn env-names
  "Names of every constant in the live kernel environment."
  []
  (into #{} (map #(str (.name ^ConstantInfo %))) (.allConstants (a/env))))

(defn- reset-env!
  "Clear the kernel environment when the development is already replayed, so
   a run starts from a fresh boot."
  []
  (when (and (some? @a/ansatz-env) (contains? (env-names) "Stmt"))
    (reset! a/ansatz-env nil)))

(declare dependency-closure theorem-names axioms-in)

(defn run-all!
  "Boot the kernel, then replay the development and `extra-forms` in the
   lifted namespace. Returns
   `{:ok? bool :forms [{:label :ok? :message?}] :added #{name} :axioms {theorem #{axiom}}}`,
   `:added` being the constants the run admitted and `:axioms` the axioms a
   theorem's dependency closure holds. `:ok?` is false when a form failed or
   `:axioms` is not empty."
  ([] (run-all! []))
  ([extra-forms]
   (reset-env!)
   (binding [a/*verbose* false] (a/load-init!))
   (let [n (create-ns (symbol lifted-ns))
         before (env-names)]
     (binding [*ns* n] (refer 'clojure.core) (alias 'a 'ansatz.core))
     (let [forms (concat
                  (map-indexed (fn [i f] [(keyword (str "sem" i)) f]) soundness/semantics-forms)
                  (map (fn [f] [(keyword (str "lemma-" (second f))) f]) soundness/lemma-forms)
                  (for [r rules/rule-ids]
                    [(keyword (str "theorem-" (name r))) (soundness/theorem-form r)])
                  (map-indexed (fn [i f] [(keyword (str "extra" i)) f]) extra-forms))
           results (mapv (fn [[label f]] (assoc (attempt n f) :label label)) forms)
           theorems (into (theorem-names)
                          (keep (fn [f]
                                  (when (and (seq? f) (= 'a/theorem (first f)))
                                    (str (second f))))
                                extra-forms))
           axioms (into {}
                        (for [t theorems
                              :let [ax (axioms-in (dependency-closure [t]))]
                              :when (seq ax)]
                          [t ax]))]
       {:ok? (and (every? :ok? results) (empty? axioms))
        :forms results
        :added (set/difference (env-names) before)
        :axioms axioms}))))

(defn lookup
  "The live constant named `n`, or nil."
  ^ConstantInfo [n]
  (env/lookup (a/env) (nm/from-string (str n))))

(defn- const-names [root]
  (let [seen (java.util.IdentityHashMap.)
        out (volatile! #{})]
    (letfn [(go [e]
              (when (and e (not (.containsKey seen e)))
                (.put seen e true)
                (cond (ex/const? e) (vswap! out conj (str (ex/const-name e)))
                      (ex/app? e) (do (go (ex/app-fn e)) (go (ex/app-arg e)))
                      (ex/lam? e) (do (go (ex/lam-type e)) (go (ex/lam-body e)))
                      (ex/forall? e) (do (go (ex/forall-type e)) (go (ex/forall-body e)))
                      (ex/let? e) (do (go (ex/let-type e)) (go (ex/let-value e))
                                      (go (ex/let-body e)))
                      (ex/mdata? e) (go (ex/mdata-expr e))
                      (ex/proj? e) (go (ex/proj-struct e)))))]
      (go root)
      @out)))

(defn refs
  "Names a constant depends on: those its type and value mention, an
   inductive's constructors, a constructor's or recursor's inductive."
  [^ConstantInfo ci]
  (cond-> (into (const-names (.type ci)) (const-names (.value ci)))
    (= ConstantInfo/INDUCT (.tag ci)) (into (map str (.ctors ci)))
    (#{ConstantInfo/CTOR ConstantInfo/RECURSOR} (.tag ci)) (conj (str (.inductName ci)))))

(defn dependency-closure
  "Every constant name reachable from `roots` through `refs`, the roots
   included, over the live environment."
  [roots]
  (loop [todo (vec (map str roots)) seen #{}]
    (if-let [n (peek todo)]
      (if (seen n)
        (recur (pop todo) seen)
        (recur (into (pop todo) (some-> (lookup n) refs)) (conj seen n)))
      seen)))

(defn theorem-names
  "The eight soundness theorem names, as strings."
  []
  (mapv (comp str rules/theorem-name) rules/rule-ids))

(defn development-closure
  "The constants of the development the eight theorems depend on: their
   dependency closure restricted to `added`, the names `run-all!` admitted."
  [added]
  (set/intersection (dependency-closure (theorem-names)) (set added)))

(defn axioms-in
  "The axioms among `names`, over the live environment."
  [names]
  (into (sorted-set)
        (filter (fn [n] (some-> (lookup n) .tag (= ConstantInfo/AXIOM))))
        names))

(defn same-constant?
  "True when two constants have the same kind, name, universe parameters,
   type and value, and for an inductive family the same shape."
  [^ConstantInfo x ^ConstantInfo y]
  (and (some? x) (some? y)
       (= (.tag x) (.tag y))
       (= (str (.name x)) (str (.name y)))
       (= (mapv str (.levelParams x)) (mapv str (.levelParams y)))
       (= (.type x) (.type y))
       (= (.value x) (.value y))
       (or (not= ConstantInfo/INDUCT (.tag x))
           (and (= (.numParams x) (.numParams y))
                (= (.numIndices x) (.numIndices y))
                (= (mapv str (.ctors x)) (mapv str (.ctors y)))))))

(defn rechecks?
  "Re-check a constant that carries a value in the kernel, under a fresh
   name with its own universe parameters: a theorem as a theorem, anything
   else as a definition. True when the kernel accepts it."
  [^ConstantInfo ci]
  (let [fresh (nm/from-string "__hive_ansatz_cbc_recheck__")
        lvls (vec (.levelParams ci))]
    (try
      (env/check-constant (a/env)
                          (if (= ConstantInfo/THM (.tag ci))
                            (env/mk-thm fresh lvls (.type ci) (.value ci))
                            (env/mk-def fresh lvls (.type ci) (.value ci))))
      true
      (catch Throwable _ false))))
