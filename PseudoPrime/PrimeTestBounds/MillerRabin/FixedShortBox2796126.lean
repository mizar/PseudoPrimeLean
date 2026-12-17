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

/-! # Fixed cuts from 2796126 to 2808896 on row 29 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1484 :
    midRow29.midSum true 1210 274 = 141085314225599288130949710631074993396645848012 := by
  decide +kernel

private theorem right1484 :
    midRow29.midSum false 1485 614 = -16673464500141214125318252411360049741533306236 := by
  decide +kernel

private theorem cell2796126 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((324443779 / 100000 : ℚ) : ℝ) ((324815597 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2796126 21 (1672162073 / 1000000) (836081037 / 500000) (742187271 / 50000000)
      (1484374547 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2796126 (235) := (fixedShort_ticks_25 psiTick_after_24).2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1484 273 614 (324443779 / 100000) (324815597 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1484, right1484]
  decide +kernel

private theorem cell2802597 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((324815597 / 100000 : ℚ) : ℝ) ((325177149 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2802597 22 (13392767 / 8000) (418523969 / 250000) (742302851 / 50000000)
      (1484605707 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2802597 (199) := (fixedShort_ticks_25 psiTick_after_24).2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1484 273 614 (324815597 / 100000) (325177149 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1484, right1484]
  decide +kernel

private theorem cell2808896 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((325177149 / 100000 : ℚ) : ℝ) ((162768411 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2808896 22 (1675976133 / 1000000) (837988067 / 500000) (742415103 / 50000000)
      (1484830211 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2808896 (68) := (fixedShort_ticks_25 psiTick_after_24).2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1484 273 614 (325177149 / 100000) (162768411 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1484, right1484]
  decide +kernel

/-- The fixed cuts on row 29 cover the closed interval from
3244.43779 to 3255.36822. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2796126 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3244.43779 3255.36822 := by
  have h := cell2796126 hrh
  have h := h.join (cell2802597 hrh)
  have h := h.join (cell2808896 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
