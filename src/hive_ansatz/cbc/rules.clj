(ns hive-ansatz.cbc.rules
  "Pure data: the eight correctness-by-construction Hoare refinement rules.

   This is the CbC rule table as DATA, with no prover and no hive-domain on
   the classpath: every rule states its tag, the shape of its conclusion, and
   each SIDE CONDITION it owes as a named premise. The order and the names
   here are the order and names `hive-domain.examples.refine` uses
   (`skip-rule`, `assign-rule`, `seq-rule`, `case-rule`, `loop-rule`,
   `call-rule`, `weaken-rule`, `strengthen-rule`), so a lockstep parity check
   against that namespace is a lookup, not a judgement call.

   Each entry also carries the name of the theorem the Ansatz kernel proves
   about it (`hs-cbc-<rule>-sound`, see `hive-ansatz.cbc.soundness`). A rule
   here with no verified theorem, or the other way round, is a parity
   failure — which is what the kernel test asserts against.

   A premise's `:form` is the CbC side condition as readable data; its
   `:kernel` is the bracket-typed Ansatz spelling the soundness theorem
   quantifies. Nothing here requires ansatz."
  (:require [clojure.string :as str]))

(def rule-ids
  "The eight rules, in the order the CbC tutorial states them."
  [:skip :assign :seq :case :loop :call :weaken :strengthen])

(defn theorem-name
  "Kernel theorem name that proves `rule` sound."
  [rule]
  (symbol (str "hs-cbc-" (name rule) "-sound")))

(defn premise
  "A named side condition of a rule."
  [rule id form kernel]
  {:rule rule :id id :form form :kernel kernel})

(defn- S [] '(arrow Nat Nat))

(def rules
  "Rule id -> the rule. `:subderivations` lists premises that are themselves
   derivations of sub-statements (`[stmt-key pre post]`); `:premises` the
   side conditions the rule owes.

   `:frame` is `:own` when the rule may move the program state (the frame
   obligation is then owed) and `:none` when it only re-states the triple.

   `:loop`'s `body-dec` is the CbC termination premise: stated, never
   assumed silently."
  {:skip
   {:id :skip
    :conclusion '(Derives P (sskip) Q fr)
    :frame :none
    :subderivations []
    :premises [(premise :skip :skip "P |= Q"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (Q s))))]}

   :assign
   {:id :assign
    :conclusion '(Derives P (sassign x e) Q fr)
    :frame :own
    :subderivations []
    :premises [(premise :assign :assign "P |= Q[x := E]"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (P s) (Q (upd s x (e s))))))
               (premise :assign :frame "x is in the frame" '(fr x))]}

   :seq
   {:id :seq
    :conclusion '(Derives P (sseq s1 s2) Q fr)
    :frame :none
    :subderivations [[:s1 'P 'M] [:s2 'M 'Q]]
    :premises []}

   :case
   {:id :case
    :conclusion '(Derives P (scase g1 s1 g2 s2) Q fr)
    :frame :none
    :subderivations []
    :premises [(premise :case :coverage "P |= g1 or g2"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (P s) (Or (hprop g1 s) (hprop g2 s)))))
               (premise :case :branch1 "{P and g1} S1 {Q}"
                        '(Valid s1 (andP P (holdsP g1)) Q fr))
               (premise :case :branch2 "{P and g2} S2 {Q}"
                        '(Valid s2 (andP P (holdsP g2)) Q fr))]}

   :loop
   {:id :loop
    :conclusion '(Derives P (sloop g inv v b it) Q fr)
    :frame :none
    :subderivations []
    :premises [(premise :loop :init "P |= I"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (inv s))))
               (premise :loop :exit "I and not g |= Q"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (And (inv s) (Not (hprop g s))) (Q s))))
               (premise :loop :frame "iterations keep the frame"
                        '(forall [s (arrow Nat Nat)] [x Nat]
                           (arrow (Not (fr x)) (= Nat ((it s) x) (s x)))))
               (premise :loop :body-inv "{I and g} body {I}"
                        '(Valid b (andP inv (holdsP g)) inv fr))
               (premise :loop :body-dec "I and g |= V decreases"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (And (inv s) (hprop g s)) (LT.lt (v (it s)) (v s)))))]}

   :call
   {:id :call
    :conclusion '(Derives P (scall cpre cpost eff) Q fr)
    :frame :own
    :subderivations []
    :premises [(premise :call :pre "P |= pre(op)"
                        '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpre s))))
               (premise :call :post "P and post(op) |= Q on the effect"
                        '(forall [s (arrow Nat Nat)]
                           (arrow (And (P s) (hprop cpost (eff s))) (Q (eff s)))))
               (premise :call :frame "the effect keeps the frame"
                        '(forall [s (arrow Nat Nat)] [x Nat]
                           (arrow (Not (fr x)) (= Nat ((eff s) x) (s x)))))]}

   :weaken
   {:id :weaken
    :conclusion '(Derives P s Q fr)
    :frame :none
    :subderivations []
    :premises [(premise :weaken :weaken "P |= P'"
                        '(forall [sig (arrow Nat Nat)] (arrow (P sig) (P' sig))))
               (premise :weaken :sub "{P'} S {Q}" '(Valid s P' Q fr))]}

   :strengthen
   {:id :strengthen
    :conclusion '(Derives P s Q fr)
    :frame :none
    :subderivations []
    :premises [(premise :strengthen :sub "{P} S {Q'}" '(Valid s P Q' fr))
               (premise :strengthen :strengthen "Q' |= Q"
                        '(forall [sig (arrow Nat Nat)] (arrow (Q' sig) (Q sig))))]}})

;; ------------------------------------------------------------------
;; queries a parity check needs
;; ------------------------------------------------------------------

(defn rule [id] (get rules id))

(defn premise-ids [id] (mapv :id (:premises (rule id))))

(defn premise-count [id] (count (:premises (rule id))))

(defn theorem-names
  "Rule id -> theorem name, for every rule."
  []
  (into (sorted-map) (map (juxt identity theorem-name)) rule-ids))

(defn table-shape
  "The comparable skeleton of the table: ids in order, each with its premise
   ids. What a lockstep parity check diffs."
  []
  (mapv (fn [id] {:id id :premises (premise-ids id)}) rule-ids))

(defn well-formed?
  "Structural invariants the table must keep, checked without a prover."
  []
  (and (= (set rule-ids) (set (keys rules)))
       (every? (fn [id] (= id (:id (rule id)))) rule-ids)
       (every? (fn [id] (contains? #{:own :none} (:frame (rule id)))) rule-ids)
       ;; `seq` owes no side condition: its premises are the two subderivations.
       (every? (fn [id] (or (seq (premise-ids id)) (seq (:subderivations (rule id)))))
               rule-ids)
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
    (str (name id) " [" (count (:premises r)) " premise(s), "
         (count (:subderivations r)) " subderivation(s), frame "
         (name (:frame r)) "]")))
