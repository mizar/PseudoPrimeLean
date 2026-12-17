/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow27

/-! # Fixed cuts from 2518646 to 2547524 on row 28 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1473 :
    midRow28.midSum true 1210 263 = 130998989520026400272416040881995953594487880424 := by
  decide +kernel

private theorem right1473 :
    midRow28.midSum false 1474 625 = -16054835498165872691234514250608288676609141048 := by
  decide +kernel

private theorem cell2518646 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((308071421 / 100000 : ℚ) : ℝ) ((9638493 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 2518646 21 (1587024259 / 1000000) (79351213 / 50000) (1473923199 / 100000000)
      (368480801 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2518646 (347) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1473 262 625 (308071421 / 100000) (9638493 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1473, right1473]
  decide +kernel

private theorem left1474 :
    midRow28.midSum true 1210 264 = 131551589195525647236319478896169305948932576648 := by
  exact ShortRow.mid_forward left1473 (k := 1473) (by decide) (by decide +kernel)

private theorem right1474 :
    midRow28.midSum false 1475 624 = -15870622319722441916686601164234010528102957184 := by
  exact ShortRow.mid_backward (k := 1474) (i := 624) right1473 (by decide +kernel)

private theorem cell2524597 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9638493 / 3125 : ℚ) : ℝ) ((3087943 / 1000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2524597 21 (317779609 / 200000) (794449023 / 500000) (737079599 / 50000000)
      (1474159203 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2524597 (196) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1474 263 624 (9638493 / 3125) (3087943 / 1000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1474, right1474]
  decide +kernel

private theorem cell2530591 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3087943 / 1000 : ℚ) : ℝ) ((77289143 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2530591 21 (79539157 / 50000) (1590783141 / 1000000) (1474396341 / 100000000)
      (737198173 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2530591 (62) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1474 263 624 (3087943 / 1000) (77289143 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1474, right1474]
  decide +kernel

private theorem cell2536588 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((77289143 / 25000 : ℚ) : ℝ) ((309495423 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2536588 21 (318533389 / 200000) (796333473 / 500000) (18432913 / 1250000)
      (294926609 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2536588 (170) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1474 263 624 (77289143 / 25000) (309495423 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1474, right1474]
  decide +kernel

private theorem cell2542204 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((309495423 / 100000 : ℚ) : ℝ) ((154908043 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2542204 21 (1594429051 / 1000000) (398607263 / 250000) (294970839 / 20000000)
      (7374271 / 500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2542204 (224) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1474 263 624 (309495423 / 100000) (154908043 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1474, right1474]
  decide +kernel

private theorem left1475 :
    midRow28.midSum true 1210 265 = 132101938047020233000578677402075753548900456160 := by
  exact ShortRow.mid_forward left1474 (k := 1474) (by decide) (by decide +kernel)

private theorem right1475 :
    midRow28.midSum false 1476 623 = -15687159437819812645882959873573080576678702820 := by
  exact ShortRow.mid_backward (k := 1475) (i := 623) right1474 (by decide +kernel)

private theorem cell2547524 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((154908043 / 50000 : ℚ) : ℝ) ((310110353 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2547524 21 (199512061 / 125000) (1596096489 / 1000000) (368765811 / 25000000)
      (1475063249 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2547524 (368) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1475 264 623 (154908043 / 50000) (310110353 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1475, right1475]
  decide +kernel

/-- The fixed cuts on row 28 cover the closed interval from
3080.71421 to 3101.10353. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2518646 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3080.71421 3101.10353 := by
  have h := cell2518646 hrh
  have h := h.join (cell2524597 hrh)
  have h := h.join (cell2530591 hrh)
  have h := h.join (cell2536588 hrh)
  have h := h.join (cell2542204 hrh)
  have h := h.join (cell2547524 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
