/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Fixed cuts from 4188161 to 4198336 on row 33 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1524 :
    midRow33.midSum true 1210 314 = 183882319248165105616601320275255181782167293364 := by
  decide +kernel

private theorem right1524 :
    midRow33.midSum false 1525 574 = -20293403140390031731369393417119062025500675196 := by
  decide +kernel

private theorem cell4188161 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((991041 / 250 : ℚ) : ℝ) ((396893997 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4188161 22 (1023249847 / 500000) (409299939 / 200000) (1524777227 / 100000000)
      (95298577 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4188161 (-42) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1524 313 574 (991041 / 250) (396893997 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1524, right1524]
  decide +kernel

private theorem left1525 :
    midRow33.midSum true 1210 315 = 184588766681870863032329678681567015856775101724 := by
  exact ShortRow.mid_forward left1524 (k := 1524) (by decide) (by decide +kernel)

private theorem right1525 :
    midRow33.midSum false 1526 573 = -20057907396221448717184232366709690369279087456 := by
  exact ShortRow.mid_backward (k := 1525) (i := 573) right1524 (by decide +kernel)

private theorem cell4198336 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((396893997 / 100000 : ℚ) : ℝ) ((397351447 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4198336 22 (1024492069 / 500000) (2048984139 / 1000000) (1525019879 / 100000000)
      (381254971 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4198336 (-33) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1525 314 573 (396893997 / 100000) (397351447 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1525, right1525]
  decide +kernel

/-- The fixed cuts on row 33 cover the closed interval from
3964.164 to 3973.51447. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_4188161 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3964.164 3973.51447 := by
  have h := cell4188161 hrh
  have h := h.join (cell4198336 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
