(ns hive-ansatz.adapters.ansatz
  "Concrete ports for a live replikativ/ansatz environment.

   ONLY this namespace touches ansatz classes (ansatz arrives via
   local.deps.edn during dev). Core namespaces stay host-neutral. It needs
   an ansatz that ships `ansatz.export.codec` (measured on 0.2.715).

   LiveAnsatzEnv wraps the global a/ansatz-env atom: overlay reads the
   kernel Env's local constant map; add-decl! swaps an immutable
   addConstant result back into the atom; verify delegates to the kernel
   checker. AnsatzCborCodec writes declarations as one CBOR item, an
   envelope `{:header {:format :ansatz-decls} :items [decl ...]}`, through
   the kernel element codec ansatz publishes for embedders."
  (:require [hive-ansatz.ports :as ports]
            [ansatz.core :as a]
            [ansatz.export.codec :as kernel-codec]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as ex]
            [ansatz.kernel.name :as nm]
            [boring.core :as boring]
            [hive-schemas.proven :as proven])
  (:import [java.nio.file Files OpenOption]
           [java.io File]))

(def ^:private kernel-registry
  "The CBOR tag registry carrying the kernel element types (Name, Level,
   Expr, ConstantInfo, RecursorRule)."
  (delay (kernel-codec/install-elements (boring/tag-registry))))

(def ^:private envelope-format :ansatz-decls)

(def ^:private thm-tag 2)

(defonce ^:private booted
  (delay (binding [a/*verbose* false]
           (when (or (nil? @a/ansatz-env)
                     (nil? (env/lookup (a/env) (nm/from-string "Nat"))))
             (a/load-init!)))))

(defn- kernel-env
  "The live kernel Env, booting the stdlib once when nothing has."
  []
  @booted
  (a/env))

(def ^:private lifted-ns
  "The namespace lifted forms are evaluated in, so the `m/=>` registration
   and the `a/defn` that consults it key on the same name."
  (let [n (create-ns 'hive-ansatz.lifted)]
    (binding [*ns* n] (refer 'clojure.core))
    n))

(defn- const-names
  "Names of every constant a kernel Expr mentions (shared subterms are
   visited once)."
  [root]
  (let [seen (java.util.IdentityHashMap.)
        out  (volatile! #{})]
    (letfn [(go [e]
              (when-not (.containsKey seen e)
                (.put seen e true)
                (cond (ex/const? e) (vswap! out conj (str (ex/const-name e)))
                      (ex/app? e)   (do (go (ex/app-fn e)) (go (ex/app-arg e)))
                      (ex/lam? e)   (do (go (ex/lam-type e)) (go (ex/lam-body e)))
                      (ex/forall? e) (do (go (ex/forall-type e)) (go (ex/forall-body e)))
                      (ex/let? e)   (do (go (ex/let-type e)) (go (ex/let-value e))
                                        (go (ex/let-body e)))
                      (ex/mdata? e) (go (ex/mdata-expr e))
                      (ex/proj? e)  (go (ex/proj-struct e)))))]
      (go root)
      @out)))

(defrecord LiveAnsatzEnv []
  ports/IProofEnv
  (overlay [_]
    (vec (.allConstants (kernel-env))))
  (present? [_ decl-name]
    (some? (env/lookup (kernel-env) (nm/from-string decl-name))))
  (add-decl! [_ decl]
    (reset! a/ansatz-env (.addConstant (kernel-env) decl))
    nil)
  (verify [_ decl]
    (boolean (env/verifies? (kernel-env) (.type decl) (.value decl))))

  ports/IDeclInfo
  (decl-name [_ decl] (str (.name decl)))
  (theorem? [_ decl] (= thm-tag (int (.tag decl))))

  ports/IDeclRefs
  (refs [_ decl]
    (vec (into (const-names (.type decl))
               (some-> (.value decl) const-names))))

  ports/IProver
  (define! [_ forms]
    (kernel-env)
    (try
      (binding [a/*verbose* false *ns* lifted-ns]
        (doseq [f forms] (eval f)))
      nil
      (catch Exception e {:error (.getMessage e)})))
  (prove! [_ theorem params prop tactics]
    (kernel-env)
    (proven/proof-failure theorem params prop tactics)))

(defrecord AnsatzCborCodec []
  ports/IDeclCodec
  (write-decls! [_ path decls]
    (let [items (vec decls)
          file (File. ^String (str path))]
      (some-> (.getParentFile file) .mkdirs)
      (Files/write (.toPath file)
                   ^bytes (boring/encode {:header {:format envelope-format}
                                          :items items}
                                         {:registry @kernel-registry})
                   ^"[Ljava.nio.file.OpenOption;" (make-array OpenOption 0))
      (count items)))
  (read-decls [_ path]
    (let [bytes (Files/readAllBytes (.toPath (File. ^String (str path))))
          {:keys [header items]} (boring/decode bytes {:registry @kernel-registry})]
      (when-not (= envelope-format (:format header))
        (throw (ex-info "Not an ansatz declaration envelope"
                        {:error :hive-ansatz/unknown-envelope
                         :path (str path)
                         :header header})))
      {:header header :decls (vec items)})))

(defn live-env [] (->LiveAnsatzEnv))
(defn cbor-codec [] (->AnsatzCborCodec))
