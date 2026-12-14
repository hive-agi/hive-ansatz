(ns hive-ansatz.ports
  "DDD ports for the hive-ansatz bounded context (ISP: three narrow
   protocols; one adapter record may satisfy several).

   Declarations are OPAQUE values end-to-end: core namespaces never touch
   prover-kernel classes — introspection goes through IDeclInfo, effects
   through IProofEnv/IDeclCodec. The concrete prover (ansatz, or anything
   else with a kernel-checkable decl model) is injected (DIP).")

(defprotocol IProofEnv
  "Effectful surface of a live prover environment."
  (overlay [this]
    "Sequence of opaque decls added on top of the backing store
     (the session's local additions). Never includes the store itself.")
  (present? [this decl-name]
    "True when `decl-name` (string) resolves in the environment.")
  (add-decl! [this decl]
    "Add an opaque decl to the environment. Returns nil.")
  (verify [this decl]
    "Kernel-check the decl's proof term against its type, under the decl's
     own level params (a universe-polymorphic theorem verifies). Returns
     boolean; anything the kernel did not admit is false."))

(defprotocol IDeclInfo
  "Pure introspection over opaque decls."
  (decl-name [this decl]
    "The decl's name as a string.")
  (theorem? [this decl]
    "True when the decl carries a kernel-checkable proof term."))

(defprotocol IDeclRefs
  "Optional: which constants a decl's type and value name. Lets an import say
   WHICH constant a failed theorem was missing."
  (refs [this decl]
    "Names (strings) of the constants the decl's type and value refer to."))

(defprotocol IStaging
  "What makes an import all-or-nothing: a scratch copy of the environment
   the kernel checks declarations into before the live environment sees any
   of them. An environment without it is not imported into."
  (stage [this]
    "A scratch copy of the environment: an IProofEnv whose additions the
     live environment does not see until `commit!`.")
  (admit! [this scratch decls]
    "Kernel-check `decls` into `scratch` in dependency order (an inductive
     block as one unit). A decl whose name the environment already holds is
     not added again when it equals the resident one (kind, level params,
     type, value, every record of a block). Returns a map from decl name to
     the reason it was not admitted: :name-not-canonical (the decl's name is
     not the name its printed string parses to, so every string-keyed view of
     it would name another constant; checked first, and it refuses the whole
     snapshot), :kernel-refused, :unresolved (names a constant nothing holds)
     or :resident-differs. Empty when all were.
     A third-party admit! MUST enforce canonicality (refuse :name-not-canonical
     before admitting anything): import! keys its report by printed names,
     and an env without IDeclResidency is asked `present?` on that string, so
     an admit! that skips the check lets one name stand for another.")
  (commit! [this scratch]
    "Make `scratch` the live environment. Returns false, installing
     nothing, when the live environment changed since `stage`."))

(defprotocol IDeclResidency
  "Optional: whether the environment holds a decl under the decl's OWN name.
   A prover name is structured data, and two different names may print the
   same string, so `present?` on the printed name can answer for another
   constant. An env without it is asked `present?` on `decl-name`."
  (resident? [this decl]
    "True when the environment holds a constant under `decl`'s name, compared
     as the prover's name value, not as its printed string."))

(defprotocol IDeclCodec
  "Serialization of opaque decls to/from a durable snapshot file."
  (write-decls! [this path decls]
    "Write decls to `path`. Returns the number written.")
  (read-decls [this path]
    "Read decls from `path`. Returns {:header map :decls [decl ...]}."))

(defprotocol IProofSource
  "A source that turns a specification into a candidate proof (DIP swap point
   for proof PROVENANCE — e.g. a Kimina-Prover front)."
  (propose [this spec]
    "Given `spec` (an NL string or a malli-derived goal), return a candidate
     proof artifact (opaque: a Lean term or ansatz-ingestable decl), or nil."))

(defprotocol IProver
  "Kernel surface a lifted foreign function is defined and proven through."
  (define! [this forms]
    "Evaluate the kernel `forms` that define a function, in order. Returns
     nil, or {:error message} when a form does not elaborate.")
  (prove! [this theorem params prop tactics]
    "nil when the kernel accepts a proof of `prop` under `params` via
     `tactics`, installing `theorem`; else the rejection message."))
