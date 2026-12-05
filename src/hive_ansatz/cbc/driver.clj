(ns hive-ansatz.cbc.driver
  "Replays the CbC soundness development against a live prover port.

   `run-all!` evaluates the semantics, the derivability relation and every
   soundness theorem in order and reports one row per form. The prover port
   IS the kernel (`IProver/prove!` → the kernel checker), so a green row means
   the kernel accepted the proof; there is no `sorry` and no assumed axiom."
  (:require [ansatz.core :as a]
            [hive-ansatz.cbc.rules :as rules]
            [hive-ansatz.cbc.soundness :as soundness]))

(defn- attempt [n form]
  (binding [*ns* n]
    (try (eval form) {:ok? true}
         (catch Throwable t {:ok? false :message (ex-message t)}))))

(defn run-all!
  "Boot the kernel, then replay the development in the lifted namespace.
   Returns `{:ok? bool :forms [{:label :ok? :message?}]}`."
  []
  (binding [a/*verbose* false] (a/load-init!))
  (let [n (create-ns (symbol soundness/lifted-ns))]
    (binding [*ns* n] (refer 'clojure.core) (alias 'a 'ansatz.core))
    (let [forms (concat
                 (map-indexed (fn [i f] [(keyword (str "sem" i)) f]) soundness/semantics-forms)
                 [["derives" soundness/derives-form]]
                 (for [r rules/rule-ids]
                   [(keyword (str "theorem-" (name r))) (soundness/theorem-form r)]))
          results (mapv (fn [[label f]] (assoc (attempt n f) :label label)) forms)]
      {:ok? (every? :ok? results) :forms results})))
