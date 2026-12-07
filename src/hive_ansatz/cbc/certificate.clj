(ns hive-ansatz.cbc.certificate
  "Prove the development in a live kernel and export the `.cbor`
   certificate: exactly the development constants the eight soundness
   theorems depend on.

   Dev/CI helper, run with ansatz on the classpath (local.deps.edn). It
   refuses to write the certificate unless every form was accepted by the
   kernel."
  (:require [hive-ansatz.cbc.driver :as driver]))

(def resource-path "resources/hive_ansatz/cbc/rules_soundness.cbor")

(defn- port-fn [sym]
  (try (requiring-resolve sym) (catch Throwable _ nil)))

(defn live-ports
  "The live env + codec pair, or nil when ansatz is not on the classpath."
  []
  (let [env-fn (port-fn 'hive-ansatz.adapters.ansatz/live-env)
        codec-fn (port-fn 'hive-ansatz.adapters.ansatz/cbor-codec)]
    (when (and env-fn codec-fn)
      {:env (env-fn) :codec (codec-fn)})))

(defn certify!
  "Prove the development, then export its dependency closure to `path`.
   `extra-forms` are replayed after the development and joined to it.
   Refuses, writing nothing, when the kernel rejected a form or when the
   dependency closure of a theorem holds an axiom. Returns the export report
   with `:proved`, the number of accepted forms."
  ([ports path] (certify! ports path []))
  ([{:keys [env codec]} path extra-forms]
   (let [run (driver/run-all! extra-forms)]
     (when-not (every? :ok? (:forms run))
       (throw (ex-info "the kernel rejected part of the development"
                       {:failures (remove :ok? (:forms run))})))
     (when (seq (:axioms run))
       (throw (ex-info "a theorem rests on an axiom"
                       {:axioms (:axioms run)})))
     (let [export! (port-fn 'hive-ansatz.persistence/export!)
           names (driver/development-closure (:added run))
           report (export! env env codec path {:include names :generated? false})]
       (assoc report :proved (count (filter :ok? (:forms run))))))))

(defn -main [& _]
  (if-let [ports (live-ports)]
    (let [report (certify! ports resource-path)]
      (println "exported" (:path report) "names:" (count (:names report))
               "proved:" (:proved report)))
    (println "SKIP: ansatz is not on the classpath")))
