(ns hive-ansatz.cbc.soundness
  "The CbC Hoare rule set as Ansatz kernel forms: a big-step semantics, the
   triple it interprets, and one soundness theorem per refinement rule.

   `semantics-forms` defines the statement language `Stmt`, the big-step
   relation `Exec : Stmt -> State -> State -> Prop` and the triple
   `Valid st fr P Q := forall s, P s -> exists t, Exec st s t /\\ Q t /\\ keeps fr s t`
   with `keeps fr s t := forall y, not (fr y) -> t y = s y` (total
   correctness with a frame: from every state satisfying P, the statement
   terminates in a state satisfying Q, and every variable outside the frame
   `fr : Nat -> Prop` keeps its value). `lemma-forms` are the helper lemmas
   the proofs use. `statements` gives the theorem for each rule; its
   hypotheses are exactly that rule's premises in `hive-ansatz.cbc.rules`.

   `Exec`: skip leaves the state; `x := e` updates one variable; `s1; s2`
   composes; `case` runs its first branch when g1 holds and its second when
   g1 does not hold and g2 does; `loop` stops when its guard does not hold
   and otherwise runs its body and loops again; `call` runs its effect only
   when its pre holds; `weaken` and `strengthen` run their child.

   Modelling scope:
   * a state is `Nat -> Nat` (variables and values are Nat), an expression
     is a total function `State -> Nat`, and a guard holds when its value
     is at least 1;
   * assignment is single-variable: hive-domain's simultaneous
     multi-assignment is not modelled;
   * the case statement is binary first-match: hive-domain's n-ary
     first-match case is not modelled;
   * the loop variant is Nat-valued, so hive-domain's `:bound` premise
     (the variant is not negative) holds by its type;
   * a call's effect is a total function of the state, and its contract
     post is a predicate over the new state only: `:old/x` references are
     not modelled;
   * a fault is the absence of an `Exec` derivation (no guard holds, the
     call's pre fails); hive-domain's other fault outcomes (unbound
     variable, out of fuel) have no counterpart;
   * the frame is a predicate over variables, `fr : Nat -> Prop`; a
     hive-domain frame, a finite set of keywords, is one such predicate
     (membership). Assignment owes `fr x`; a call owes that its effect
     changes no variable outside the frame."
  (:require [hive-ansatz.cbc.rules :as rules]))

(def semantics-forms
  "Kernel definitions the theorems are stated over, in admission order."
  '[(a/inductive Stmt []
      (sskip)
      (sassign [x Nat] [e (arrow (arrow Nat Nat) Nat)])
      (sseq [s1 Stmt] [s2 Stmt])
      (scase [g1 (arrow (arrow Nat Nat) Nat)] [s1 Stmt]
             [g2 (arrow (arrow Nat Nat) Nat)] [s2 Stmt])
      (sloop [g (arrow (arrow Nat Nat) Nat)] [b Stmt])
      (scall [cpre (arrow (arrow Nat Nat) Nat)] [cpost (arrow (arrow Nat Nat) Nat)]
             [eff (arrow (arrow Nat Nat) (arrow Nat Nat))])
      (sweaken [s Stmt])
      (sstrengthen [s Stmt]))

    (a/defn holds [e :- (arrow (arrow Nat Nat) Nat), s :- (arrow Nat Nat)] Bool
      (Nat.ble 1 (e s)))
    (a/defn hprop [e :- (arrow (arrow Nat Nat) Nat), s :- (arrow Nat Nat)] Prop
      (= Bool (holds e s) Bool.true))
    (a/defn holdsP [e :- (arrow (arrow Nat Nat) Nat)] (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (hprop e s)))
    (a/defn andP [p :- (arrow (arrow Nat Nat) Prop), q :- (arrow (arrow Nat Nat) Prop)]
      (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (And (p s) (q s))))
    (a/defn varEq [v :- (arrow (arrow Nat Nat) Nat), n :- Nat] (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (= Nat (v s) n)))
    (a/defn varLt [v :- (arrow (arrow Nat Nat) Nat), n :- Nat] (arrow (arrow Nat Nat) Prop)
      (fn [s :- (arrow Nat Nat)] (LT.lt (v s) n)))
    (a/defn upd [s :- (arrow Nat Nat), x :- Nat, v :- Nat] (arrow Nat Nat)
      (fn [y :- Nat] (if (BEq.beq y x) v (s y))))

    (a/inductive Exec [] :in Prop :indices [st Stmt, s (arrow Nat Nat), t (arrow Nat Nat)]
      (eskip [s (arrow Nat Nat)] :where [Stmt.sskip s s])
      (eassign [x Nat] [e (arrow (arrow Nat Nat) Nat)] [s (arrow Nat Nat)]
               :where [(Stmt.sassign x e) s (upd s x (e s))])
      (eseq [s1 Stmt] [s2 Stmt] [s (arrow Nat Nat)] [t (arrow Nat Nat)] [u (arrow Nat Nat)]
            [h1 (Exec s1 s t)] [h2 (Exec s2 t u)]
            :where [(Stmt.sseq s1 s2) s u])
      (ecase1 [g1 (arrow (arrow Nat Nat) Nat)] [s1 Stmt] [g2 (arrow (arrow Nat Nat) Nat)] [s2 Stmt]
              [s (arrow Nat Nat)] [t (arrow Nat Nat)] [hg (hprop g1 s)] [h (Exec s1 s t)]
              :where [(Stmt.scase g1 s1 g2 s2) s t])
      (ecase2 [g1 (arrow (arrow Nat Nat) Nat)] [s1 Stmt] [g2 (arrow (arrow Nat Nat) Nat)] [s2 Stmt]
              [s (arrow Nat Nat)] [t (arrow Nat Nat)] [hn (Not (hprop g1 s))] [hg (hprop g2 s)]
              [h (Exec s2 s t)]
              :where [(Stmt.scase g1 s1 g2 s2) s t])
      (eloopdone [g (arrow (arrow Nat Nat) Nat)] [b Stmt] [s (arrow Nat Nat)]
                 [hn (Not (hprop g s))]
                 :where [(Stmt.sloop g b) s s])
      (eloopstep [g (arrow (arrow Nat Nat) Nat)] [b Stmt] [s (arrow Nat Nat)] [t (arrow Nat Nat)]
                 [u (arrow Nat Nat)] [hg (hprop g s)] [h1 (Exec b s t)]
                 [h2 (Exec (Stmt.sloop g b) t u)]
                 :where [(Stmt.sloop g b) s u])
      (ecall [cpre (arrow (arrow Nat Nat) Nat)] [cpost (arrow (arrow Nat Nat) Nat)]
             [eff (arrow (arrow Nat Nat) (arrow Nat Nat))] [s (arrow Nat Nat)]
             [hp (hprop cpre s)]
             :where [(Stmt.scall cpre cpost eff) s (eff s)])
      (eweaken [s0 Stmt] [s (arrow Nat Nat)] [t (arrow Nat Nat)] [h (Exec s0 s t)]
               :where [(Stmt.sweaken s0) s t])
      (estrengthen [s0 Stmt] [s (arrow Nat Nat)] [t (arrow Nat Nat)] [h (Exec s0 s t)]
                   :where [(Stmt.sstrengthen s0) s t]))

    (a/defn keeps [fr :- (arrow Nat Prop), s :- (arrow Nat Nat), t :- (arrow Nat Nat)] Prop
      (forall [y Nat] (arrow (Not (fr y)) (= Nat (t y) (s y)))))

    (a/defn Valid [st :- Stmt, fr :- (arrow Nat Prop), pre :- (arrow (arrow Nat Nat) Prop),
                   post :- (arrow (arrow Nat Nat) Prop)] Prop
      (forall [sigma (arrow Nat Nat)]
        (arrow (pre sigma)
               (Exists (fn [t :- (arrow Nat Nat)]
                         (And (Exec st sigma t) (And (post t) (keeps fr sigma t))))))))])

(def lemma-forms
  "The helper lemmas, in admission order. `exec-det`: `Exec` is
   deterministic. `keeps-refl` and `keeps-trans`: keeping the frame is
   reflexive and transitive. `upd-keeps`: assigning a variable inside the
   frame keeps every variable outside it. `loop-aux`: under the loop's body
   premises, from every state satisfying the invariant whose variant is
   below `n`, the loop terminates in a state satisfying the invariant and
   not the guard, and every variable outside the frame keeps its value."
  '[(a/theorem exec-det
      [st Stmt, s (arrow Nat Nat), t1 (arrow Nat Nat), h1 (Exec st s t1)]
      (forall [t2 (arrow Nat Nat)] (arrow (Exec st s t2) (= (arrow Nat Nat) t1 t2)))
      (induction h1)
      (intro t2 k) (cases k) (rfl)
      (intro t2 k) (cases k) (rfl)
      (rename_i s1 s2 s t u h1 h2 ih1 ih2) (intro t2 k) (cases k) (rename_i t' k1 k2)
      (apply ih2) (rw [(ih1 t' k1)]) (exact k2)
      (rename_i g1 s1 g2 s2 s t hg h ih) (intro t2 k) (cases k)
      (rename_i hg' k') (exact (ih t2 k'))
      (rename_i hn' hg2' k') (exact (absurd hg hn'))
      (rename_i g1 s1 g2 s2 s t hn hg h ih) (intro t2 k) (cases k)
      (rename_i hg' k') (exact (absurd hg' hn))
      (rename_i hn' hg2' k') (exact (ih t2 k'))
      (rename_i g b s hn) (intro t2 k) (cases k)
      (rfl)
      (rename_i t' hg' k1 k2) (exact (absurd hg' hn))
      (rename_i g b s t u hg h1 h2 ih1 ih2) (intro t2 k) (cases k)
      (rename_i hn') (exact (absurd hg hn'))
      (rename_i t' hg' k1 k2) (apply ih2) (rw [(ih1 t' k1)]) (exact k2)
      (intro t2 k) (cases k) (rfl)
      (rename_i s0 s t h ih) (intro t2 k) (cases k) (rename_i k') (exact (ih t2 k'))
      (rename_i s0 s t h ih) (intro t2 k) (cases k) (rename_i k') (exact (ih t2 k')))

    (a/theorem keeps-refl [fr (arrow Nat Prop), s (arrow Nat Nat)] (keeps fr s s)
      (intro y hy) (rfl))

    (a/theorem keeps-trans
      [fr (arrow Nat Prop), s (arrow Nat Nat), t (arrow Nat Nat), u (arrow Nat Nat)
       h1 (keeps fr s t), h2 (keeps fr t u)]
      (keeps fr s u)
      (intro y hy) (exact (Eq.trans (h2 y hy) (h1 y hy))))

    (a/theorem upd-keeps
      [fr (arrow Nat Prop), s (arrow Nat Nat), x Nat, v Nat, hx (fr x)]
      (keeps fr s (upd s x v))
      (intro y hy)
      (apply (Or.elim (Bool.eq_false_or_eq_true (BEq.beq y x))))
      (intro ht)
      (have heq (= Nat y x)) (exact (of_decide_eq_true ht))
      (exact (absurd (Eq.mpr (congrArg fr heq) hx) hy))
      (intro hf) (unfold upd) (rw [hf]))

    (a/theorem loop-aux
      [g (arrow (arrow Nat Nat) Nat), b Stmt, fr (arrow Nat Prop),
       inv (arrow (arrow Nat Nat) Prop), v (arrow (arrow Nat Nat) Nat)
       hinv (Valid b fr (andP inv (holdsP g)) inv)
       hdec (forall [v0 Nat] (Valid b fr (andP (andP inv (holdsP g)) (varEq v v0)) (varLt v v0)))
       n Nat]
      (forall [s (arrow Nat Nat)]
        (arrow (LT.lt (v s) n)
               (arrow (inv s)
                      (Exists (fn [t :- (arrow Nat Nat)]
                                (And (Exec (Stmt.sloop g b) s t)
                                     (And (And (inv t) (Not (hprop g t))) (keeps fr s t))))))))
      (induction n)
      (intro s hlt hi) (exact (absurd hlt (Nat.not_lt_zero (v s))))
      (rename_i n ih) (intro s hlt hi)
      (apply (Or.elim (Bool.eq_false_or_eq_true (holds g s))))
      (intro hg)
      (rcases (hinv s (And.intro hi hg)) [t [e1 [i1 k1]]])
      (rcases (hdec (v s) s (And.intro (And.intro hi hg) rfl)) [t' [e2 [d2 k2]]])
      (rw [(exec-det b s t e1 t' e2)] at i1)
      (have d3 (LT.lt (v t') (v s))) (exact d2)
      (have hl (LT.lt (v t') n)) (exact (Nat.lt_of_lt_of_le d3 (Nat.le_of_lt_succ hlt)))
      (rcases (ih t' hl i1) [u [e3 [r3 k3]]])
      (apply (Exists.intro u)) (constructor) (exact (Exec.eloopstep g b s t' u hg e2 e3))
      (exact (And.intro r3 (keeps-trans fr s t' u k2 k3)))
      (intro hf)
      (have hn (Not (hprop g s))) (intro hh)
      (exact (Bool.false_ne_true (Eq.trans (Eq.symm hf) hh)))
      (apply (Exists.intro s)) (constructor) (exact (Exec.eloopdone g b s hn))
      (exact (And.intro (And.intro hi hn) (keeps-refl fr s))))])

(def helper-names
  "The kernel names `lemma-forms` declares."
  (mapv second lemma-forms))

;; ------------------------------------------------------------------
;; the eight soundness theorems
;; ------------------------------------------------------------------

(def statements
  "rule id -> {:paramv [name type ...] :prop form :tactics [...]}. `:prop`
   is `Valid <the rule's statement> fr P Q`; the binders of `:paramv` whose
   type is a proposition are the rule's premises. Every theorem quantifies
   the frame `fr`; assign and call owe a frame premise, the other rules
   keep the frame by reflexivity and transitivity."
  (sorted-map
   :skip
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'h '(forall [s (arrow Nat Nat)] (arrow (P s) (Q s)))]
    :prop '(Valid Stmt.sskip fr P Q)
    :tactics '[(intro sigma hin) (apply (Exists.intro sigma)) (constructor)
               (exact (Exec.eskip sigma)) (exact (And.intro (h sigma hin) (keeps-refl fr sigma)))]}

   :assign
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop), 'x 'Nat, 'e '(arrow (arrow Nat Nat) Nat)
             'h '(forall [s (arrow Nat Nat)] (arrow (P s) (Q (upd s x (e s)))))
             'hx '(fr x)]
    :prop '(Valid (Stmt.sassign x e) fr P Q)
    :tactics '[(intro sigma hin) (apply (Exists.intro (upd sigma x (e sigma)))) (constructor)
               (exact (Exec.eassign x e sigma))
               (exact (And.intro (h sigma hin) (upd-keeps fr sigma x (e sigma) hx)))]}

   :seq
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'M '(arrow (arrow Nat Nat) Prop)
             'Q '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop), 's1 'Stmt, 's2 'Stmt
             'h1 '(Valid s1 fr P M), 'h2 '(Valid s2 fr M Q)]
    :prop '(Valid (Stmt.sseq s1 s2) fr P Q)
    :tactics '[(intro sigma hin)
               (rcases (h1 sigma hin) [t [e1 [m1 k1]]])
               (rcases (h2 t m1) [u [e2 [q2 k2]]])
               (apply (Exists.intro u)) (constructor)
               (exact (Exec.eseq s1 s2 sigma t u e1 e2))
               (exact (And.intro q2 (keeps-trans fr sigma t u k1 k2)))]}

   :case
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'g1 '(arrow (arrow Nat Nat) Nat), 's1 'Stmt
             'g2 '(arrow (arrow Nat Nat) Nat), 's2 'Stmt
             'hc '(forall [s (arrow Nat Nat)] (arrow (P s) (Or (hprop g1 s) (hprop g2 s))))
             'h1 '(Valid s1 fr (andP P (holdsP g1)) Q)
             'h2 '(Valid s2 fr (andP P (holdsP g2)) Q)]
    :prop '(Valid (Stmt.scase g1 s1 g2 s2) fr P Q)
    :tactics '[(intro sigma hin)
               (apply (Or.elim (Bool.eq_false_or_eq_true (holds g1 sigma))))
               (intro hg)
               (rcases (h1 sigma (And.intro hin hg)) [t [e q]])
               (apply (Exists.intro t)) (constructor)
               (exact (Exec.ecase1 g1 s1 g2 s2 sigma t hg e)) (exact q)
               (intro hf)
               (have hn (Not (hprop g1 sigma))) (intro hh)
               (exact (Bool.false_ne_true (Eq.trans (Eq.symm hf) hh)))
               (apply (Or.elim (hc sigma hin))) (intro hg1) (exact (absurd hg1 hn)) (intro hg2)
               (rcases (h2 sigma (And.intro hin hg2)) [t [e q]])
               (apply (Exists.intro t)) (constructor)
               (exact (Exec.ecase2 g1 s1 g2 s2 sigma t hn hg2 e)) (exact q)]}

   :loop
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'g '(arrow (arrow Nat Nat) Nat), 'b 'Stmt
             'inv '(arrow (arrow Nat Nat) Prop), 'v '(arrow (arrow Nat Nat) Nat)
             'init '(forall [s (arrow Nat Nat)] (arrow (P s) (inv s)))
             'exit '(forall [s (arrow Nat Nat)] (arrow (And (inv s) (Not (hprop g s))) (Q s)))
             'hinv '(Valid b fr (andP inv (holdsP g)) inv)
             'hdec '(forall [v0 Nat]
                      (Valid b fr (andP (andP inv (holdsP g)) (varEq v v0)) (varLt v v0)))]
    :prop '(Valid (Stmt.sloop g b) fr P Q)
    :tactics '[(intro sigma hin)
               (rcases (loop-aux g b fr inv v hinv hdec (Nat.succ (v sigma)) sigma
                                 (Nat.lt_succ_self (v sigma)) (init sigma hin))
                       [t [e [r k]]])
               (apply (Exists.intro t)) (constructor) (exact e) (exact (And.intro (exit t r) k))]}

   :call
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'fr '(arrow Nat Prop)
             'cpre '(arrow (arrow Nat Nat) Nat), 'cpost '(arrow (arrow Nat Nat) Nat)
             'eff '(arrow (arrow Nat Nat) (arrow Nat Nat))
             'hpre '(forall [s (arrow Nat Nat)] (arrow (P s) (hprop cpre s)))
             'hcontract '(forall [s (arrow Nat Nat)] (arrow (hprop cpre s) (hprop cpost (eff s))))
             'hpost '(forall [s (arrow Nat Nat)]
                      (arrow (And (P s) (hprop cpost (eff s))) (Q (eff s))))
             'heff '(forall [s (arrow Nat Nat)]
                      (forall [y Nat] (arrow (Not (fr y)) (= Nat (eff s y) (s y)))))]
    :prop '(Valid (Stmt.scall cpre cpost eff) fr P Q)
    :tactics '[(intro sigma hin) (apply (Exists.intro (eff sigma))) (constructor)
               (exact (Exec.ecall cpre cpost eff sigma (hpre sigma hin)))
               (exact (And.intro (hpost sigma (And.intro hin (hcontract sigma (hpre sigma hin))))
                                 (heff sigma)))]}

   :weaken
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'P' '(arrow (arrow Nat Nat) Prop)
             'Q '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop), 's 'Stmt
             'h '(forall [sig (arrow Nat Nat)] (arrow (P sig) (P' sig)))
             'hd '(Valid s fr P' Q)]
    :prop '(Valid (Stmt.sweaken s) fr P Q)
    :tactics '[(intro sigma hin) (rcases (hd sigma (h sigma hin)) [t [e q]])
               (apply (Exists.intro t)) (constructor)
               (exact (Exec.eweaken s sigma t e)) (exact q)]}

   :strengthen
   {:paramv ['P '(arrow (arrow Nat Nat) Prop), 'Q '(arrow (arrow Nat Nat) Prop)
             'Q' '(arrow (arrow Nat Nat) Prop), 'fr '(arrow Nat Prop), 's 'Stmt
             'hd '(Valid s fr P Q')
             'h '(forall [sig (arrow Nat Nat)] (arrow (Q' sig) (Q sig)))]
    :prop '(Valid (Stmt.sstrengthen s) fr P Q)
    :tactics '[(intro sigma hin) (rcases (hd sigma hin) [t [e [q k]]])
               (apply (Exists.intro t)) (constructor)
               (exact (Exec.estrengthen s sigma t e)) (exact (And.intro (h t q) k))]}))

(defn theorem-form
  "The full `a/theorem` form for `rule`, or nil when the rule is unknown."
  [rule]
  (when-let [{:keys [paramv prop tactics]} (get statements rule)]
    (list* 'a/theorem (rules/theorem-name rule) (vec paramv) prop tactics)))

(defn all-theorem-forms
  "The eight theorem forms, in rule-table order."
  []
  (mapv theorem-form rules/rule-ids))

(def parameter-types
  "Binder types that name a parameter of a statement, not a hypothesis:
   predicates, expressions, effects, statements, variables."
  #{'Nat 'Stmt
    '(arrow Nat Prop)
    '(arrow (arrow Nat Nat) Prop)
    '(arrow (arrow Nat Nat) Nat)
    '(arrow (arrow Nat Nat) (arrow Nat Nat))})

(defn hypotheses
  "The hypothesis types the theorem for `rule` quantifies in `statements`
   (default `statements`), as a multiset of printed forms: every binder
   whose type is not in `parameter-types`."
  ([rule] (hypotheses statements rule))
  ([statements rule]
   (->> (:paramv (get statements rule))
        (partition 2)
        (map second)
        (remove parameter-types)
        (map pr-str)
        frequencies)))

(defn declared
  "The inductives and definitions `semantics-forms` declares:
   `{:inductives {name [[ctor field-count] ...]} :definitions [name ...]}`."
  []
  (reduce (fn [acc form]
            (case (first form)
              a/inductive
              (let [[_ nm _params & body] form
                    ctors (filter seq? body)]
                (assoc-in acc [:inductives (str nm)]
                          (mapv (fn [c] [(str (first c)) (count (filter vector? (rest c)))]) ctors)))
              a/defn (update acc :definitions conj (str (second form)))
              acc))
          {:inductives {} :definitions []}
          semantics-forms))
