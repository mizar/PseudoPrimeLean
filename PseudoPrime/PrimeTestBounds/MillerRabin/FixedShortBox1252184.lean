/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21

/-! # Fixed cuts from 1252184 to 1263361 on row 21 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1404 :
    midRow21.midSum true 1210 194 = 75986636715827072501546861893011100772115224232 := by
  decide +kernel

private theorem right1404 :
    midRow21.midSum false 1405 694 = -11314388609115130650900663885401191554926724420 := by
  decide +kernel

private theorem cell1252184 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((218039521 / 100000 : ℚ) : ℝ) ((218291189 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1252184 20 (279752569 / 250000) (1119010277 / 1000000) (175504997 / 12500000)
      (1404039981 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1252184 (21) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1404 193 694 (218039521 / 100000) (218291189 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1404, right1404]
  decide +kernel

private theorem cell1255112 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((218291189 / 100000 : ℚ) : ℝ) ((21853041 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1255112 20 (280079453 / 250000) (1120317813 / 1000000) (702136767 / 50000000)
      (1404273539 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1255112 (65) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1404 193 694 (218291189 / 100000) (21853041 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1404, right1404]
  decide +kernel

private theorem cell1257899 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((21853041 / 10000 : ℚ) : ℝ) ((109382123 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1257899 20 (224312193 / 200000) (560780483 / 500000) (70224767 / 5000000)
      (280899069 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1257899 (33) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1404 193 694 (21853041 / 10000) (109382123 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1404, right1404]
  decide +kernel

private theorem cell1260626 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((109382123 / 50000 : ℚ) : ℝ) ((5474963 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1260626 20 (1122776023 / 1000000) (140347003 / 125000) (175588987 / 12500000)
      (1404711901 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1260626 (-65) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1404 193 694 (109382123 / 50000) (5474963 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1404, right1404]
  decide +kernel

private theorem cell1263361 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5474963 / 2500 : ℚ) : ℝ) ((219228117 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1263361 20 (1123993327 / 1000000) (70249583 / 62500) (175616077 / 12500000)
      (1404928621 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1263361 (-113) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1404 193 694 (5474963 / 2500) (219228117 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1404, right1404]
  decide +kernel

/-- The fixed cuts on row 21 cover the closed interval from
2180.39521 to 2192.28117. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1252184 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2180.39521 2192.28117 := by
  have h := cell1252184 hrh
  have h := h.join (cell1255112 hrh)
  have h := h.join (cell1257899 hrh)
  have h := h.join (cell1260626 hrh)
  have h := h.join (cell1263361 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
