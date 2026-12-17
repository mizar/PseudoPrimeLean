/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneF
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34B
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow34Tail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneTail

/-! # Ordinary comparisons around the second exceptional interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem single (hrh : RiemannHypothesis) :
    RowBudget lowRow1 1 400204434385363060401223322870443471859223680
      89964491235505066808768000000000000000000000 := by
  intro m D h
  apply low_one_bound_1 hrh
  norm_num only at h ⊢
  exact h

/-- The 21 ordinary comparisons from 80.72237 through 88.67645
use row 1 at multiplier one and row 34 at multiplier three. -/
theorem before_second_band (hrh : RiemannHypothesis) : LowInterval 80.72237 88.67645 := by
  have h :=
    LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1128 low_34_score_1128
      (8072237 / 100000) (4057827 / 50000) 4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1143 low_34_score_1143
        (4057827 / 50000) (203503 / 2500) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1151 low_34_score_1151
        (203503 / 2500) (8164157 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1159 low_34_score_1159
        (8164157 / 100000) (8188157 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1167 low_34_score_1167
        (8188157 / 100000) (4105983 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1175 low_34_score_1175
        (4105983 / 50000) (1029453 / 12500) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1183 low_34_score_1183
        (1029453 / 12500) (8259097 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1191 low_34_score_1191
        (8259097 / 100000) (8282459 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1199 low_34_score_1199
        (8282459 / 100000) (8305711 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1207 low_34_score_1207
        (8305711 / 100000) (4164409 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1215 low_34_score_1215
        (4164409 / 50000) (8351709 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1223 low_34_score_1223
        (8351709 / 100000) (1679449 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1239 low_34_score_1239
        (1679449 / 20000) (8464899 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1263 low_34_score_1263
        (8464899 / 100000) (4254629 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1278 low_34_score_1278
        (4254629 / 50000) (8531053 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1286 low_34_score_1286
        (8531053 / 100000) (8574509 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1302 low_34_score_1302
        (8574509 / 100000) (4330271 / 50000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1332 low_34_score_1332
        (4330271 / 50000) (1753283 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1371 low_34_score_1371
        (1753283 / 20000) (8807267 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1386 low_34_score_1386
        (8807267 / 100000) (8847733 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1401 low_34_score_1401
        (8847733 / 100000) (1773529 / 20000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  norm_num only at h ⊢
  exact h

/-- The 6 ordinary comparisons from 89.892 through 93.00947
use row 1 at multiplier one and row 34 at multiplier three. -/
theorem after_second_band (hrh : RiemannHypothesis) : LowInterval 89.892 93.00947 := by
  have h :=
    LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1454 low_34_score_1454
      (22473 / 250) (4521171 / 50000) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1474 low_34_score_1474
        (4521171 / 50000) (908033 / 10000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1489 low_34_score_1489
        (908033 / 10000) (9155243 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1518 low_34_score_1518
        (9155243 / 100000) (9210803 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1539 low_34_score_1539
        (9210803 / 100000) (9247179 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  have h :=
    h.join
      (LowInterval.of_scores (single hrh) (low_34_budget_3 hrh) low_1_score_1553 low_34_score_1553
        (9247179 / 100000) (9300947 / 100000) 4 (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
