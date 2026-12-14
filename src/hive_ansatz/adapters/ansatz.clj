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
  (:import [ansatz.kernel ConstantInfo ConstantInfo$RecursorRule Env]
           [java.nio.file Files OpenOption]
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
  "The kernel Names (not their printed strings) of every constant a kernel
   Expr mentions (shared subterms are visited once)."
  [root]
  (let [seen (java.util.IdentityHashMap.)
        out  (volatile! #{})]
    (letfn [(go [e]
              (when-not (.containsKey seen e)
                (.put seen e true)
                (cond (ex/const? e) (vswap! out conj (ex/const-name e))
                      (ex/app? e)   (do (go (ex/app-fn e)) (go (ex/app-arg e)))
                      (ex/lam? e)   (do (go (ex/lam-type e)) (go (ex/lam-body e)))
                      (ex/forall? e) (do (go (ex/forall-type e)) (go (ex/forall-body e)))
                      (ex/let? e)   (do (go (ex/let-type e)) (go (ex/let-value e))
                                        (go (ex/let-body e)))
                      (ex/mdata? e) (go (ex/mdata-expr e))
                      (ex/proj? e)  (do (vswap! out conj (ex/proj-type-name e))
                                        (go (ex/proj-struct e))))))]
      (go root)
      @out)))

(defn- decl-refs
  "Kernel Names of the constants `decl`'s type and value mention."
  [^ConstantInfo decl]
  (into (const-names (.type decl)) (some-> (.value decl) const-names)))

(defn canonical-name?
  "True when the kernel Name `n` is the Name its printed string parses to.
   (Name/mkStr ANONYMOUS \"R.law\") prints \"R.law\" but is one component, and
   (mkStr Foo \"1\") prints \"Foo.1\" but is not (mkNum Foo 1): every
   string-keyed view (reports, present?, export) would name another constant.
   A printed name that does not parse back (a digit-only component too big
   for a Long makes from-string throw) is not canonical: false, never a throw.
   Printing `n` happens inside the guard too, so nil, a Name with a nil
   component, or anything whose printing throws, reads false."
  [n]
  (try (let [s (str n)]
         (= n (nm/from-string s)))
       (catch Throwable _ false)))

(def ^:private probe-root
  "The reserved probe namespace. `kernel-verifies?` re-checks a theorem under
   a fresh Name below it, and `admit` refuses any snapshot decl at or below it
   (:reserved-name), so no import can squat the name a check runs under."
  (delay (nm/from-string "_hive_ansatz_verify_probe_")))

(defn reserved-name?
  "True when the kernel Name `n` is the probe root or lies below it.
   Fail-closed: a Name that cannot be walked reads reserved."
  [n]
  (try (loop [^ansatz.kernel.Name m n]
         (cond (nil? m) false
               (= m @probe-root) true
               (.isAnonymous m) false
               :else (recur (.prefix m))))
       (catch Throwable _ true)))

(defn fresh-probe-name
  "A Name below the reserved probe root, distinct on every call (gensym)."
  []
  (nm/mk-str @probe-root (str (gensym "p"))))

(def ^:private probe-attempts 3)

(defn- absent-probe-name
  "A fresh probe Name that `env` does not hold, confirmed by lookup in that
   env, or nil when every attempt was held (the caller then fails closed)."
  [^Env env]
  (some #(when (nil? (env/lookup env %)) %)
        (repeatedly probe-attempts #(fresh-probe-name))))

(defn kernel-verifies?
  "True only when the kernel admits `decl`'s value as a proof of its type
   under the decl's OWN level params: `check-constant` of a theorem carrying
   the decl's type, value and level params, under a fresh name, which is the
   check admission runs. `env/verifies?` rebuilds the theorem with NO level
   params, so it reads every universe-polymorphic theorem false (X.brecOn.eq
   of each recursive inductive). Fail-closed: a missing type or value, a
   value citing the decl's own name (the kernel never admits a theorem that
   cites itself; in an env holding the decl the citation would resolve to
   it), a level param the decl does not declare, or any kernel refusal reads
   false.

   The check runs under a probe Name chosen fresh per call below the
   reserved probe root and confirmed absent by lookup in `env` (retried a
   few times; false when every candidate is held), so no decl an env holds
   can make an honest theorem read false. `admit` refuses snapshot decls in
   that namespace (:reserved-name).

   It does NOT check cycles by itself: in an env where decls were planted
   unchecked (def D := T, thm T := D) it can read true. It relies on
   `admit`'s readiness ordering (a unit reaches the kernel only when every
   constant it cites is already held), and ports/add-decl! has no callers."
  [^Env env ^ConstantInfo decl]
  (boolean
   (and (some? (.type decl)) (some? (.value decl))
        (not (contains? (decl-refs decl) (.name decl)))
        (when-let [probe (absent-probe-name env)]
          (try (env/check-constant env (env/mk-thm probe (vec (.levelParams decl))
                                                   (.type decl) (.value decl)))
               true
               (catch Throwable _ false))))))

(defn- rule-key [^ConstantInfo$RecursorRule r]
  [(.ctor r) (.nfields r) (.rhs r)])

(defn same-decl?
  "True when `a` and `b` are the same declaration: kind, name, level params,
   type, value (the raw `.value` field, so an OPAQUE's value counts too), and
   every field an inductive type, constructor or recursor record carries.
   Level params compare by name: an alpha-equal rename ({u} vs {v}) is a
   different decl, so it fails closed as :resident-differs."
  [^ConstantInfo a ^ConstantInfo b]
  (and (= (.tag a) (.tag b))
       (= (.name a) (.name b))
       (= (vec (.levelParams a)) (vec (.levelParams b)))
       (= (.type a) (.type b))
       (= (.value a) (.value b))
       (= (.getHintsCode a) (.getHintsCode b))
       (= (.safety a) (.safety b))
       (= (.quotKind a) (.quotKind b))
       (= (vec (.all a)) (vec (.all b)))
       (= (.numParams a) (.numParams b))
       (= (.numIndices a) (.numIndices b))
       (= (vec (.ctors a)) (vec (.ctors b)))
       (= (.numNested a) (.numNested b))
       (= (.isRec a) (.isRec b))
       (= (.isReflexive a) (.isReflexive b))
       (= (.isUnsafe a) (.isUnsafe b))
       (= (.inductName a) (.inductName b))
       (= (.cidx a) (.cidx b))
       (= (.numFields a) (.numFields b))
       (= (.numMotives a) (.numMotives b))
       (= (.numMinors a) (.numMinors b))
       (= (mapv rule-key (.rules a)) (mapv rule-key (.rules b)))
       (= (.isK a) (.isK b))))

(defn- admission-units
  "`decls` grouped as the kernel admits them: an inductive block (its types,
   constructors and recursors) is one unit, every other decl a unit alone."
  [decls]
  (let [by-name (into {} (map (juxt #(.name ^ConstantInfo %) identity)) decls)
        block (fn [^ConstantInfo d]
                (cond
                  (or (.isInduct d) (.isRecursor d)) (set (.all d))
                  (.isCtor d) (some->> (get by-name (.inductName d))
                                       (#(.all ^ConstantInfo %)) set)))]
    (vals (reduce (fn [units ^ConstantInfo d]
                    (update units (or (block d) [::decl (.name d)]) (fnil conj []) d))
                  {} decls))))

(defn- admit-unit
  "`env` with `unit` checked in by the kernel: an inductive block through the
   bundle check (the kernel regenerates the block and requires every record
   to equal what it generated), any other decl through `check-constant`.
   Throws when the kernel refuses."
  ^Env [^Env env unit]
  (if (some #(.isInduct ^ConstantInfo %) unit)
    (let [inductives (filter #(.isInduct ^ConstantInfo %) unit)
          ^ConstantInfo head (first inductives)]
      (env/check-inductive-bundle
       env (env/mk-inductive-bundle (seq (.levelParams head)) (.numParams head) (.isUnsafe head)
                                    inductives
                                    (filter #(.isCtor ^ConstantInfo %) unit)
                                    (filter #(.isRecursor ^ConstantInfo %) unit))))
    (reduce env/check-constant env unit)))

(defn admit
  "Check `decls` into a copy of the kernel Env `base` without touching
   `base` (the Env is immutable) and answer `{:env :refused}`. A decl whose
   name `base` holds is not checked again when it equals the resident decl
   (`same-decl?`), and is refused as :resident-differs when it does not: a
   snapshot may not give a resident name another meaning. The other units
   are admitted in dependency order; a unit the kernel refuses is
   :kernel-refused, one naming a constant nothing holds (or a refused decl)
   is :unresolved. `:refused` maps decl names to those reasons.

   Before anything else, a decl whose kernel Name is not the Name its
   printed string parses to (`canonical-name?`) refuses the whole snapshot
   as :name-not-canonical: reports, `present?` and export key by that string,
   so such a decl would be reported, skipped or attested under another
   constant's name. Next, a decl at or below the reserved probe root
   (`reserved-name?`) refuses the whole snapshot as :reserved-name: that is
   the namespace `kernel-verifies?` checks theorems under. Identity,
   readiness and units below key by Name objects."
  [^Env base decls]
  (let [name-of #(str (.name ^ConstantInfo %))
        resident #(env/lookup base (.name ^ConstantInfo %))
        uncanonical (into {} (for [d decls
                                   :when (not (canonical-name? (.name ^ConstantInfo d)))]
                               [(name-of d) :name-not-canonical]))
        reserved (into {} (for [d decls
                                :when (reserved-name? (.name ^ConstantInfo d))]
                            [(name-of d) :reserved-name]))
        squatted (into {} (for [d decls
                                :let [r (resident d)]
                                :when (and r (not (same-decl? r d)))]
                            [(name-of d) :resident-differs]))]
    (cond
      (seq uncanonical) {:env base :refused uncanonical}
      (seq reserved) {:env base :refused reserved}
      (seq squatted) {:env base :refused squatted}
      :else
      (let [units (remove #(every? resident %) (admission-units decls))
            needs (into {} (map (fn [unit]
                                  (let [own (set (map #(.name ^ConstantInfo %) unit))]
                                    [unit (remove own (mapcat decl-refs unit))])))
                        units)]
        (loop [e base pending units refused {}]
          (let [held? #(some? (env/lookup e %))
                ready (filter #(every? held? (needs %)) pending)]
            (if (empty? ready)
              {:env e
               :refused (into refused (for [u pending d u] [(name-of d) :unresolved]))}
              (let [[e refused] (reduce (fn [[e refused] unit]
                                          (try [(admit-unit e unit) refused]
                                               (catch Throwable _
                                                 [e (into refused (map (fn [d] [(name-of d) :kernel-refused])) unit)])))
                                        [e refused] ready)]
                (recur e (remove (set ready) pending) refused)))))))))

(defrecord ScratchEnv [state base]
  ports/IProofEnv
  (overlay [_] (vec (.allConstants ^Env @state)))
  (present? [_ decl-name] (some? (env/lookup @state (nm/from-string decl-name))))
  (add-decl! [_ decl] (swap! state #(.addConstant ^Env % decl)) nil)
  (verify [_ decl] (kernel-verifies? @state decl))
  ports/IDeclResidency
  (resident? [_ decl] (some? (env/lookup @state (.name ^ConstantInfo decl)))))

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
    (kernel-verifies? (kernel-env) decl))

  ports/IStaging
  (stage [_]
    (let [base (kernel-env)]
      (->ScratchEnv (atom base) base)))
  (admit! [_ scratch decls]
    (let [{:keys [env refused]} (admit @(:state scratch) decls)]
      (when (empty? refused) (reset! (:state scratch) env))
      refused))
  (commit! [_ scratch]
    (compare-and-set! a/ansatz-env (:base scratch) @(:state scratch)))

  ports/IDeclInfo
  (decl-name [_ decl] (str (.name decl)))
  (theorem? [_ decl] (= thm-tag (int (.tag decl))))

  ports/IDeclResidency
  (resident? [_ decl]
    (some? (env/lookup (kernel-env) (.name ^ConstantInfo decl))))

  ports/IDeclRefs
  (refs [_ decl]
    (mapv str (decl-refs decl)))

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
