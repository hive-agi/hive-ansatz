(ns hive-ansatz.assay.nested-list-test
  "ASSAY-LOOP-T3b: structural recursion over (List (List Nat)).

   History: up to Ansatz 0.2.116 the typed surface match over
   `List (List Nat)` counted the `head : List Nat` field of `cons` as
   recursive (its type has head constant `List`), so the minor premise got
   two IH binders where `List.rec` supplies one, and the kernel rejected the
   definition. The only route then was the explicit `List.rec` eliminator.

   Measured on Ansatz 0.2.715: the typed match form is `match-as`, and
   `match-as` over `List (List Nat)` elaborates, uses the head row as a plain
   field, and reduces under `rfl`. The explicit eliminator still works too.
   What remains refused is the pre-0.2.715 spelling `match`, which fails at
   elaboration with 'match: unsupported pattern'.

   These tests pin all three facts. They run only when ansatz is on the
   classpath."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest testing is]]
            [hive-ansatz.assay.certify :as certify]
            [hive-ansatz.ports :as ports]))

(def ^:private rows
  "Three rows: sums 3, 3 and 0, so 6 in total and 3 rows."
  [[1 2] [3] []])

(def ^:private row-sum
  '(ansatz.core/defn hatest_rowsum [xs :- (List Nat)] Nat
     (match-as xs (List Nat) Nat (nil 0) (cons [hd tl] (+ hd (hatest_rowsum tl))))))

(def ^:private nested-match
  "Typed match over the nested list: the head row feeds a second checker,
   the tail is the only recursive call."
  '(ansatz.core/defn hatest_rows_match [rows :- (List (List Nat))] Nat
     (match-as rows (List (List Nat)) Nat
               (nil 0)
               (cons [hd tl] (+ (hatest_rowsum hd) (hatest_rows_match tl))))))

(def ^:private nested-count
  "Minimal shape of the old defect: the head field is not used at all."
  '(ansatz.core/defn hatest_rows_count [rows :- (List (List Nat))] Nat
     (match-as rows (List (List Nat)) Nat (nil 0) (cons [hd tl] (+ 1 (hatest_rows_count tl))))))

(def ^:private legacy-match
  "The pre-0.2.715 spelling of the same definition."
  '(ansatz.core/defn hatest_rows_legacy [rows :- (List (List Nat))] Nat
     (match rows (List (List Nat)) Nat (nil 0) (cons [hd tl] (+ 1 (hatest_rows_legacy tl))))))

(def ^:private nested-rec
  "The explicit eliminator, one IH per the real recursor."
  '(ansatz.core/defn hatest_rows_rec [rows :- (List (List Nat))] Nat
     (List.rec 0 (fn [hd :- (List Nat) tl :- (List (List Nat)) ih :- Nat]
                   (+ (hatest_rowsum hd) ih))
               rows)))

(defn- value-prop [f v] (list '= 'Nat (list f rows) v))

(deftest nested-list-match-as-elaborates
  (if-let [kp (certify/default-prover)]
    (do
      (is (nil? (ports/define! kp [row-sum nested-match nested-count]))
          "match-as over (List (List Nat)) must elaborate on 0.2.715")
      (testing "the nested match reduces: kernel proves the true value, rejects a false one"
        (is (nil? (ports/prove! kp "hatest_rows_match_ok" [] (value-prop 'hatest_rows_match 6) '[(rfl)])))
        (is (some? (ports/prove! kp "hatest_rows_match_bad" [] (value-prop 'hatest_rows_match 7) '[(rfl)])))
        (is (nil? (ports/prove! kp "hatest_rows_count_ok" [] (value-prop 'hatest_rows_count 3) '[(rfl)])))
        (is (some? (ports/prove! kp "hatest_rows_count_bad" [] (value-prop 'hatest_rows_count 2) '[(rfl)])))))
    (is (nil? (certify/default-prover)) "ansatz absent: nested match not exercised")))

(deftest nested-list-legacy-match-refused
  (if-let [kp (certify/default-prover)]
    (let [r (ports/define! kp [legacy-match])]
      (is (and (:error r) (str/includes? (:error r) "match: unsupported pattern"))
          (str "the pre-0.2.715 `match` spelling is accepted again; revisit match-as: " (pr-str r))))
    (is (nil? (certify/default-prover)) "ansatz absent: legacy spelling not exercised")))

(deftest nested-list-rec-eliminator
  (if-let [kp (certify/default-prover)]
    (do
      (is (nil? (ports/define! kp [row-sum nested-rec])))
      (testing "the eliminator form reduces: kernel proves the true value, rejects a false one"
        (is (nil? (ports/prove! kp "hatest_rows_rec_ok" [] (value-prop 'hatest_rows_rec 6) '[(rfl)])))
        (is (some? (ports/prove! kp "hatest_rows_rec_bad" [] (value-prop 'hatest_rows_rec 7) '[(rfl)])))))
    (is (nil? (certify/default-prover)) "ansatz absent: eliminator not exercised")))
