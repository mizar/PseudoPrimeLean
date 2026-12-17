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

/-! # Fixed cuts from 1381833 to 1397165 on row 22 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1413 :
    midRow22.midSum true 1210 203 = 82422553567060700028923291629538972465001657956 := by
  decide +kernel

private theorem right1413 :
    midRow22.midSum false 1414 685 = -11988045842854311100598228508958150875363187512 := by
  decide +kernel

private theorem cell1381833 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4578253 / 2000 : ℚ) : ℝ) ((57298343 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1381833 20 (117551393 / 100000) (1175513931 / 1000000) (1413892141 / 100000000)
      (706946073 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1381833 (-77) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1413 202 685 (4578253 / 2000) (57298343 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1413, right1413]
  decide +kernel

private theorem left1414 :
    midRow22.midSum true 1210 204 = 82832373095605295321640721536710733240846242244 := by
  exact ShortRow.mid_forward left1413 (k := 1413) (by decide) (by decide +kernel)

private theorem right1414 :
    midRow22.midSum false 1415 684 = -11851426039820464404926124958301538264215889104 := by
  exact ShortRow.mid_backward (k := 1414) (i := 684) right1413 (by decide +kernel)

private theorem cell1385265 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((57298343 / 25000 : ℚ) : ℝ) ((45889481 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1385265 20 (1176972811 / 1000000) (294243203 / 250000) (1414140199 / 100000000)
      (353535051 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1385265 (112) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1414 203 684 (57298343 / 25000) (45889481 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1414, right1414]
  decide +kernel

private theorem cell1388374 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((45889481 / 20000 : ℚ) : ℝ) ((4593971 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1388374 20 (36821651 / 31250) (1178292833 / 1000000) (1414364381 / 100000000)
      (707182193 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1388374 (49) := (fixedShort_ticks_09 psiTick_after_08).2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1414 203 684 (45889481 / 20000) (4593971 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1414, right1414]
  decide +kernel

private theorem cell1391452 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4593971 / 2000 : ℚ) : ℝ) ((229939893 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1391452 20 (294899559 / 250000) (1179598237 / 1000000) (707292917 / 50000000)
      (1414585839 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1391452 (57) := (fixedShort_ticks_09 psiTick_after_08).2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1414 203 684 (4593971 / 2000) (229939893 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1414, right1414]
  decide +kernel

private theorem cell1394412 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((229939893 / 100000 : ℚ) : ℝ) ((115082021 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1394412 20 (590426117 / 500000) (236170447 / 200000) (282959667 / 20000000)
      (70739917 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1394412 (143) := (fixedShort_ticks_09 psiTick_after_08).2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1414 203 684 (229939893 / 100000) (115082021 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1414, right1414]
  decide +kernel

private theorem cell1397165 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((115082021 / 50000 : ℚ) : ℝ) ((115200081 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1397165 20 (1182017343 / 1000000) (18469021 / 15625) (353748893 / 25000000)
      (1414995577 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1397165 (-83) := (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1414 203 684 (115082021 / 50000) (115200081 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1414, right1414]
  decide +kernel

/-- The fixed cuts on row 22 cover the closed interval from
2289.1265 to 2304.00162. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1381833 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2289.1265 2304.00162 := by
  have h := cell1381833 hrh
  have h := h.join (cell1385265 hrh)
  have h := h.join (cell1388374 hrh)
  have h := h.join (cell1391452 hrh)
  have h := h.join (cell1394412 hrh)
  have h := h.join (cell1397165 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
