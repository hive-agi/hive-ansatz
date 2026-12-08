(ns hive-ansatz.cbc.rules
  "Pure data: the eight correctness-by-construction Hoare refinement rules.

   Every rule states its tag, the triple its theorem concludes, and each
   premise it owes, by name. A premise's `:form` is the side condition as
   readable text; its `:kernel` is the Ansatz type the rule's soundness
   theorem (`hs-cbc-<rule>-sound`, see `hive-ansatz.cbc.soundness`)
   quantifies as a hypothesis. A sub-triple premise is a `Valid` triple
   about a sub-statement.

   `:abstracted` maps a hive-domain premise the kernel model does not state
   as a hypothesis to what discharges it. Every triple carries the frame
   `fr : Nat -> Prop` (the variables a statement may change); assign and
   call owe a `:frame` premise, the other rules pass the frame to their
   sub-triples. Nothing here requires ansatz.")

(def rule-ids
  "The eight rules, in the order the CbC tutorial states them."
  [:skip :assign :seq :case :loop :call :weaken :strengthen])

(defn theorem-name
  "Kernel theorem name that proves `rule` sound."
  [rule]
  (symbol (str "hs-cbc-" (name rule) "-sound")))

(defn premise
  "A named premise of a rule."
  [rule id form kernel]
  {:rule rule :id id :form form :kernel kernel})

(def rules
  "Rule id -> the rule: `:conclusion` is the triple its theorem proves,
   `:premises` the premises it owes, in order."
  {:skip
   {:id :skip
    :conclusion '(Valid Stmt.sskip fr P Q)
    :premises [(premise :skip :skip "P |= Q"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (Q s))))]}

   :assign
   {:id :assign
    :conclusion '(Valid (Stmt.sassign x e) fr P Q)
    :premises [(premise :assign :assign "P |= Q[x := E]"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (P s) (Q (upd s x (e s))))))
               (premise :assign :frame "x is in the frame"
                        '(fr x))]}

   :seq
   {:id :seq
    :conclusion '(Valid (Stmt.sseq s1 s2) fr P Q)
    :premises [(premise :seq :sub-1 "{P} S1 {M}" '(Valid s1 fr P M))
               (premise :seq :sub-2 "{M} S2 {Q}" '(Valid s2 fr M Q))]}

   :case
   {:id :case
    :conclusion '(Valid (Stmt.scase g1 s1 g2 s2) fr P Q)
    :premises [(premise :case :coverage "P |= g1 or g2"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (P s) (Or (hprop g1 s) (hprop g2 s)))))
               (premise :case :branch-1 "{P and g1} S1 {Q}"
                        '(Valid s1 fr (andP P (holdsP g1)) Q))
               (premise :case :branch-2 "{P and g2} S2 {Q}"
                        '(Valid s2 fr (andP P (holdsP g2)) Q))]}

   :loop
   {:id :loop
    :conclusion '(Valid (Stmt.sloop g b) fr P Q)
    :premises [(premise :loop :init "P |= I"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (inv s))))
               (premise :loop :exit "I and not G |= Q"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (And (inv s) (Not (hprop g s))) (Q s))))
               (premise :loop :inv "{I and G} body {I}"
                        '(Valid b fr (andP inv (holdsP g)) inv))
               (premise :loop :dec "{I and G and V = v0} body {V < v0}, for every v0"
                        '(forall [v0 Nat]
                           (Valid b fr (andP (andP inv (holdsP g)) (varEq v v0)) (varLt v v0))))]
    :abstracted {:bound "V >= 0 holds by the variant's type: v : State -> Nat"}}

   :call
   {:id :call
    :conclusion '(Valid (Stmt.scall cpre cpost eff) fr P Q)
    :premises [(premise :call :pre "P |= pre(op)"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpre s))))
               (premise :call :contract "the operation's contract: pre(op) |= post(op) after its effect"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (hprop cpre s) (hprop cpost (eff s)))))
               (premise :call :post "P on the old state and post(op) |= Q on the new state"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (And (P s) (hprop cpost (eff s))) (Q (eff s)))))
               (premise :call :frame "the operation's effect changes no variable outside the frame"
                        '(forall [s (arrow Nat Nat)]
                           (forall [y Nat] (arrow (Not (fr y)) (= Nat (eff s y) (s y))))))]}

   :weaken
   {:id :weaken
    :conclusion '(Valid (Stmt.sweaken s) fr P Q)
    :premises [(premise :weaken :weaken "P |= P'"
                        '(forall [sig (arrow Nat Nat)] (arrow (P sig) (P' sig))))
               (premise :weaken :sub "{P'} S {Q}" '(Valid s fr P' Q))]}

   :strengthen
   {:id :strengthen
    :conclusion '(Valid (Stmt.sstrengthen s) fr P Q)
    :premises [(premise :strengthen :sub "{P} S {Q'}" '(Valid s fr P Q'))
               (premise :strengthen :strengthen "Q' |= Q"
                        '(forall [sig (arrow Nat Nat)] (arrow (Q' sig) (Q sig))))]}})

(defn rule [id] (get rules id))

(defn premise-ids [id] (mapv :id (:premises (rule id))))

(defn premise-count [id] (count (:premises (rule id))))

(defn theorem-names
  "Rule id -> theorem name, for every rule."
  []
  (into (sorted-map) (map (juxt identity theorem-name)) rule-ids))

(defn table-shape
  "The comparable skeleton of the table: ids in order, each with its premise
   ids."
  []
  (mapv (fn [id] {:id id :premises (premise-ids id)}) rule-ids))

(defn well-formed?
  "Structural invariants the table must keep, checked without a prover."
  []
  (and (= (set rule-ids) (set (keys rules)))
       (every? (fn [id] (= id (:id (rule id)))) rule-ids)
       (every? (fn [id] (seq (premise-ids id))) rule-ids)
       (every? (fn [id] (apply distinct? (premise-ids id))) rule-ids)
       (every? (fn [id] (every? #(= id (:rule %)) (:premises (rule id)))) rule-ids)
       (= 8 (count rules))))

(defn unknown-rule->reason
  "`nil` when `id` is a rule, else the refusal a lifter reports."
  [id]
  (when-not (contains? rules id)
    {:reason :no-rule :tag id}))

(defn describe
  "One-line summary, used by the tests' failure messages."
  [id]
  (when-let [r (rule id)]
    (str (name id) " [" (count (:premises r)) " premise(s)"
         (when-let [ab (:abstracted r)] (str ", abstracted " (pr-str (vec (keys ab)))))
         "]")))
