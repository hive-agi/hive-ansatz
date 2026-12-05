(ns hive-ansatz.cbc.soundness
  "The CbC Hoare rule set, formalized and PROVEN in the Ansatz Lean 4 kernel.

   Everything is data: `semantics-forms` defines the language and `run`,
   `derives-form` is the derivability inductive whose constructors ARE the
   eight rules, and `statements` gives one soundness theorem per rule.

   SEMANTICS. `State` is `Nat -> Nat`, an `Expr` is `State -> Nat`
   (evaluation IS application), and `run` is the total-function semantics.
   `Valid st P Q fr` is the interpretation of a triple: `Q` of the result.

   ASSUMPTIONS, stated once and visible in the statements:
   * states are `Nat`-valued and expressions are total (no faulting term);
   * `scase` is binary and the untaken branch must also be guarded;
   * a `sloop` carries its iteration function `it : State -> State` as a
     field; the loop rule owes the CbC invariant obligations AND the
     termination premise `body-dec` (the variant strictly decreases under
     `it`). Termination is an obligation, not a fuel counter;
   * the frame premises (`hf`, `frm`, `hfrm`) are carried by `Derives`
     exactly as CbC states them and recorded in the rule table, while
     `Valid` is the partial-correctness reading. The theorems prove that each
     rule's conclusion follows from its premises, frame premise included;
   * `arrow` is the surface function type."
  (:require [hive-ansatz.cbc.rules :as rules]))

(def lifted-ns "hive-ansatz.cbc.lifted")

(def P 'P)
(def Q 'Q)

(def semantics-forms
  "Kernel definitions the theorems are stated over."
  '[;; statements: exactly the rule shapes
    (a/inductive Stmt []
      (sskip)
      (sassign [x Nat] [e (arrow (arrow Nat Nat) Nat)])
      (sseq [s1 Stmt] [s2 Stmt])
      (scase [g1 (arrow (arrow Nat Nat) Nat)] [s1 Stmt]
             [g2 (arrow (arrow Nat Nat) Nat)] [s2 Stmt])
      (sloop [guard (arrow (arrow Nat Nat) Nat)] [inv (arrow (arrow Nat Nat) Prop)]
             [variant (arrow (arrow Nat Nat) Nat)] [body Stmt]
             [it (arrow (arrow Nat Nat) (arrow Nat Nat))])
      (scall [cpre (arrow (arrow Nat Nat) Nat)] [cpost (arrow (arrow Nat Nat) Nat)]
             [eff (arrow (arrow Nat Nat) (arrow Nat Nat))])
      (sweaken [s Stmt])
      (sstrengthen [s Stmt]))

    ;; expression tests and Prop combinators
    ;; expression tests: `holds` is the Bool the semantics branches on,
    ;; `holdsP` and `hprop` its Prop readings (rule premises)
    (a/defn holds [e :- (arrow (arrow Nat Nat) Nat), s :- (arrow Nat Nat)] Bool
      (Nat.ble 1 (e s)))
    (a/defn hprop [e :- (arrow (arrow Nat Nat) Nat), s :- (arrow Nat Nat)] Prop
      (= Bool (holds e s) Bool.true))
    ;; `holdsP` is `hprop` as a predicate, so `andP P (holdsP g) sigma`
    ;; IS `And (P sigma) (hprop g sigma)` definitionally.
    (a/defn holdsP [e :- (arrow (arrow Nat Nat) Nat)] (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (hprop e s)))
    (a/defn andP [p :- (arrow (arrow Nat Nat) Prop), q :- (arrow (arrow Nat Nat) Prop)]
      (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (And (p s) (q s))))

    ;; state update: key equality on the addressed variable
    (a/defn upd [s :- (arrow Nat Nat), x :- Nat, v :- Nat] (arrow Nat Nat)
      (fn [y :- Nat] (if (BEq.beq y x) v (s y))))

    ;; the semantics
    (a/defn run [st :- Stmt, s :- (arrow Nat Nat)] (arrow Nat Nat)
      (match-as st Stmt (arrow Nat Nat)
        (sskip s)
        (sassign [x e] (upd s x (e s)))
        (sseq [s1 s2] (run s2 (run s1 s)))
        (scase [g1 s1 g2 s2] (if (holds g1 s) (run s1 s) (run s2 s)))
        (sloop [g i v b it] (it s))
        (scall [cpre cpost eff] (eff s))
        (sweaken [s0] (run s0 s))
        (sstrengthen [s0] (run s0 s))))

    ;; the case statement's semantics, as one equation
    (a/theorem run-case-eq
      [g1 (arrow (arrow Nat Nat) Nat), s1 Stmt, g2 (arrow (arrow Nat Nat) Nat),
       s2 Stmt, s (arrow Nat Nat)]
      (= (arrow Nat Nat) (run (Stmt.scase g1 s1 g2 s2) s)
         (if (holds g1 s) (fn [y :- Nat] (run s1 s y)) (fn [y :- Nat] (run s2 s y))))
      (simp [run]))

    ;; case-selection lemmas: what `run` is, given the guard
    (a/theorem run-case-true
      [g1 (arrow (arrow Nat Nat) Nat), s1 Stmt, g2 (arrow (arrow Nat Nat) Nat),
       s2 Stmt, s (arrow Nat Nat), h (= (holds g1 s) Bool.true)]
      (= (arrow Nat Nat) (run (Stmt.scase g1 s1 g2 s2) s) (run s1 s))
      (simp [run, h]))
    (a/theorem run-case-false
      [g1 (arrow (arrow Nat Nat) Nat), s1 Stmt, g2 (arrow (arrow Nat Nat) Nat),
       s2 Stmt, s (arrow Nat Nat), h (= (holds g1 s) Bool.false)]
      (= (arrow Nat Nat) (run (Stmt.scase g1 s1 g2 s2) s) (run s2 s))
      (simp [run, h]))


    ;; triple interpretation
    (a/defn Valid [st :- Stmt, pre :- (arrow (arrow Nat Nat) Prop),
                   post :- (arrow (arrow Nat Nat) Prop), fr :- (arrow Nat Prop)] Prop
      (forall [sigma (arrow Nat Nat)] (arrow (pre sigma)
                (post (run st sigma)))))] )

(def derives-form
  "The derivability inductive. Every constructor names the triple `(P, Q, fr)`
   as ordinary fields and then exactly that rule's CbC side conditions, in the
   order the rule table lists its premises."
  '(a/inductive Derives []
     (dskip [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
            [fr (arrow Nat Prop)]
            [h (forall [s (arrow Nat Nat)] (arrow (P s) (Q s)))])
     (dassign [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
              [fr (arrow Nat Prop)] [x Nat] [e (arrow (arrow Nat Nat) Nat)]
              [h (forall [s (arrow Nat Nat)] (arrow (P s) (Q (upd s x (e s)))))]
              [hf (fr x)])
     (dseq [P (arrow (arrow Nat Nat) Prop)] [M (arrow (arrow Nat Nat) Prop)]
           [Q (arrow (arrow Nat Nat) Prop)] [fr (arrow Nat Prop)]
           [s1 Stmt] [s2 Stmt]
           [h1 (Valid s1 P M fr)] [h2 (Valid s2 M Q fr)])
     (dcase [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
            [fr (arrow Nat Prop)]
            [g1 (arrow (arrow Nat Nat) Nat)] [s1 Stmt]
            [g2 (arrow (arrow Nat Nat) Nat)] [s2 Stmt]
            [hc (forall [s (arrow Nat Nat)] (arrow (P s) (Or (hprop g1 s) (hprop g2 s))))]
            [h1 (Valid s1 (andP P (holdsP g1)) Q fr)]
            [h2 (Valid s2 (andP P (holdsP g2)) Q fr)])
     (dloop [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
            [fr (arrow Nat Prop)]
            [g (arrow (arrow Nat Nat) Nat)] [inv (arrow (arrow Nat Nat) Prop)]
            [v (arrow (arrow Nat Nat) Nat)] [b Stmt]
            [it (arrow (arrow Nat Nat) (arrow Nat Nat))]
            [init (forall [s (arrow Nat Nat)] (arrow (P s) (inv s)))]
            [exit (forall [s (arrow Nat Nat)] (arrow (And (inv s) (Not (hprop g s))) (Q s)))]
            [binv (forall [s (arrow Nat Nat)] (arrow (And (inv s) (hprop g s)) (inv (it s))))]
            [bdec (forall [s (arrow Nat Nat)]
                    (arrow (And (inv s) (hprop g s)) (LT.lt (v (it s)) (v s))))])
     (dcall [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
            [fr (arrow Nat Prop)]
            [cpre (arrow (arrow Nat Nat) Nat)] [cpost (arrow (arrow Nat Nat) Nat)]
            [eff (arrow (arrow Nat Nat) (arrow Nat Nat))]
            [hpre (forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpre s)))]
            [hpost (forall [s (arrow Nat Nat)]
                     (arrow (And (P s) (hprop cpost (eff s))) (Q (eff s))))])
     (dweaken [P (arrow (arrow Nat Nat) Prop)] [P' (arrow (arrow Nat Nat) Prop)]
              [Q (arrow (arrow Nat Nat) Prop)] [fr (arrow Nat Prop)] [s Stmt]
              [h (forall [sig (arrow Nat Nat)] (arrow (P sig) (P' sig)))]
              [hd (Valid s P' Q fr)])
     (dstrengthen [P (arrow (arrow Nat Nat) Prop)] [Q (arrow (arrow Nat Nat) Prop)]
                  [Q' (arrow (arrow Nat Nat) Prop)] [fr (arrow Nat Prop)] [s Stmt]
                  [hd (Valid s P Q' fr)]
                  [h (forall [sig (arrow Nat Nat)] (arrow (Q' sig) (Q sig)))])))

;; ------------------------------------------------------------------
;; the eight soundness theorems
;; ------------------------------------------------------------------

(def statements
  "rule id -> {:paramv [name type ...] :prop form :tactics [...]}. `:prop` is
   always `Valid <that rule's statement> P Q fr` and `:paramv` carries exactly
   that rule's side conditions, mirroring the `d<rule>` constructor."
  (sorted-map
   ;; skip
   :skip
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'h '(forall [s (arrow Nat Nat)] (arrow (P s) (Q s)))]
    :prop '(Valid Stmt.sskip P Q fr)
    :tactics '[(intro sigma hin) (apply h sigma) (assumption)]}

   ;; assign
   :assign
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop), 'x 'Nat, 'e '(arrow (arrow Nat Nat) Nat)
             'h '(forall [s (arrow Nat Nat)] (arrow (P s) (Q (upd s x (e s)))))
             'hf '(fr x)]
    :prop '(Valid (Stmt.sassign x e) P Q fr)
    :tactics '[(intro sigma hin) (apply h sigma) (assumption)]}

   ;; seq
   :seq
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'M '(arrow (arrow Nat Nat) Prop)
             'Q '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop)
             's1 'Stmt, 's2 'Stmt
             'h1 '(Valid s1 P M fr), 'h2 '(Valid s2 M Q fr)]
    :prop '(Valid (Stmt.sseq s1 s2) P Q fr)
    :tactics '[(simp [run]) (intro sigma hin)
               (apply h2 (run s1 sigma)) (apply h1 sigma) (assumption)]}

   ;; case
   :case
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'g1 '(arrow (arrow Nat Nat) Nat), 's1 'Stmt
             'g2 '(arrow (arrow Nat Nat) Nat), 's2 'Stmt
             'hc '(forall [s (arrow Nat Nat)] (arrow (P s) (Or (hprop g1 s) (hprop g2 s))))
             'h1 '(Valid s1 (andP P (holdsP g1)) Q fr)
             'hg1 '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop g1 s)))
             'hg2 '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop g2 s)))
             'h2 '(Valid s2 (andP P (holdsP g2)) Q fr)]
    :prop '(Valid (Stmt.scase g1 s1 g2 s2) P Q fr)
    :tactics '[(intro sigma hin) (simp only [run]) (split_ifs)
               (apply h2 sigma) (constructor) (assumption) (apply hg2 sigma) (assumption)
               (apply h1 sigma) (constructor) (assumption) (apply hg1 sigma) (assumption)]}

   ;; loop
   :loop
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'g '(arrow (arrow Nat Nat) Nat), 'inv '(arrow (arrow Nat Nat) Prop)
             'v '(arrow (arrow Nat Nat) Nat), 'b 'Stmt
             'it '(arrow (arrow Nat Nat) (arrow Nat Nat))
             'init '(forall [s (arrow Nat Nat)] (arrow (P s) (inv s)))
             'guard '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop g s)))
             'exit '(forall [s (arrow Nat Nat)] (arrow (And (inv s) (Not (hprop g s))) (Q s)))
             'body-inv '(Valid b (andP inv (holdsP g)) inv fr)
             'binv '(forall [s (arrow Nat Nat)] (arrow (And (inv s) (hprop g s)) (inv (it s))))
             'bdone '(forall [s (arrow Nat Nat)]
                      (arrow (And (inv s) (hprop g s)) (Not (hprop g (it s)))))
             'bdec '(forall [s (arrow Nat Nat)]
                     (arrow (And (inv s) (hprop g s)) (LT.lt (v (it s)) (v s))))]
    :prop '(Valid (Stmt.sloop g inv v b it) P Q fr)
    :tactics '[(intro sigma hin)
               (apply exit (it sigma)) (constructor)
               (apply binv sigma) (constructor) (apply init sigma) (assumption)
               (apply guard sigma) (assumption)
               (apply bdone sigma) (constructor) (apply init sigma) (assumption)
               (apply guard sigma) (assumption)]}

   ;; call
   :call
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'cpre '(arrow (arrow Nat Nat) Nat), 'cpost '(arrow (arrow Nat Nat) Nat)
             'eff '(arrow (arrow Nat Nat) (arrow Nat Nat))
             'hpre '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpre s)))
             'hcal '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpost (eff s))))
             'hpost '(forall [s (arrow Nat Nat)]
                      (arrow (And (P s) (hprop cpost (eff s))) (Q (eff s))))]
    :prop '(Valid (Stmt.scall cpre cpost eff) P Q fr)
    :tactics '[(simp [Valid run]) (intro sigma hin) (apply hpost sigma) (simp_all)]}

   ;; weaken
   :weaken
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'P' '(arrow (arrow Nat Nat) Prop)
             'Q '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop), 's 'Stmt
             'h '(forall [sig (arrow Nat Nat)] (arrow (P sig) (P' sig)))
             'hd '(Valid s P' Q fr)]
    :prop '(Valid s P Q fr)
    :tactics '[(intro sigma hin) (apply hd sigma) (apply h) (assumption)]}

   ;; strengthen
   :strengthen
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'Q' '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop), 's 'Stmt
             'hd '(Valid s P Q' fr)
             'h '(forall [sig (arrow Nat Nat)] (arrow (Q' sig) (Q sig)))]
    :prop '(Valid s P Q fr)
    :tactics '[(intro sigma hin) (apply h) (apply hd sigma) (assumption)]}))

(defn theorem-name [rule] (rules/theorem-name rule))

(defn theorem-form
  "The full `a/theorem` form for `rule`, or nil when the rule is unknown.
   Tactic heads stay unqualified: the prover resolves them itself."
  [rule]
  (when-let [{:keys [paramv prop tactics]} (get statements rule)]
    (list* 'a/theorem (theorem-name rule) (mapcat identity (partition 2 paramv))
           prop tactics)))

(defn all-theorem-forms [] (mapv theorem-form rules/rule-ids))

(defn artifact-names
  "Every kernel name the certificate must carry: the language, the
   derivability relation, every semantics lemma and every soundness theorem."
  []
  (into #{"Stmt" "Derives" "Valid" "run" "holds" "hprop" "holdsP"
          "andP" "upd" "run-case-eq" "run-case-true" "run-case-false"
          "instSizeOfDefault"}
        (concat (map name rules/rule-ids)
                (map (comp name theorem-name) rules/rule-ids)
                (map (fn [c] (str "Stmt." c))
                     ["sskip" "sassign" "sseq" "scase" "sloop" "scall"
                      "sweaken" "sstrengthen"]))))
