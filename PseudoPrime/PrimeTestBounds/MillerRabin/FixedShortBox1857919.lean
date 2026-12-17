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

/-! # Fixed cuts from 1857919 to 1885191 on row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1443 :
    midRow25.midSum true 1210 233 = 104996241895006245707227705325266630176505883688 := by
  decide +kernel

private theorem right1443 :
    midRow25.midSum false 1444 655 = -13864201382603921924521463929506801308796615016 := by
  decide +kernel

private theorem cell1857919 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((132496977 / 50000 : ℚ) : ℝ) ((132664081 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1857919 21 (85190939 / 62500) (54522201 / 40000) (721748379 / 50000000)
      (1443496763 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1857919 (90) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1443 232 655 (132496977 / 50000) (132664081 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1443, right1443]
  decide +kernel

private theorem cell1862659 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((132664081 / 50000 : ℚ) : ℝ) ((265655209 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1862659 21 (682396329 / 500000) (1364792659 / 1000000) (1443751557 / 100000000)
      (721875781 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1862659 (62) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1443 232 655 (132664081 / 50000) (265655209 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1443, right1443]
  decide +kernel

private theorem left1444 :
    midRow25.midSum true 1210 234 = 105471972167299800695523125892419626863861524580 := by
  exact ShortRow.mid_forward left1443 (k := 1443) (by decide) (by decide +kernel)

private theorem right1444 :
    midRow25.midSum false 1445 654 = -13705611350111638429039379670696457350453215992 := by
  exact ShortRow.mid_backward (k := 1444) (i := 654) right1443 (by decide +kernel)

private theorem cell1867302 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((265655209 / 100000 : ℚ) : ℝ) ((16624311 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 1867302 21 (136649259 / 100000) (1366492591 / 1000000) (722000257 / 50000000)
      (1444000519 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1867302 (-122) := (fixedShort_ticks_16 psiTick_after_15).2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1444 233 654 (265655209 / 100000) (16624311 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1444, right1444]
  decide +kernel

private theorem cell1872047 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16624311 / 6250 : ℚ) : ℝ) ((53261693 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1872047 21 (273645537 / 200000) (684113843 / 500000) (722127151 / 50000000)
      (1444254307 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1872047 (-90) := (fixedShort_ticks_16 psiTick_after_15).2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1444 233 654 (16624311 / 6250) (53261693 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1444, right1444]
  decide +kernel

private theorem cell1876595 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((53261693 / 20000 : ℚ) : ℝ) ((266614803 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1876595 21 (1369888681 / 1000000) (684944341 / 500000) (28889939 / 2000000)
      (288899391 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1876595 (-72) := (fixedShort_ticks_16 psiTick_after_15).2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1444 233 654 (53261693 / 20000) (266614803 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1444, right1444]
  decide +kernel

private theorem cell1880960 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((266614803 / 100000 : ℚ) : ℝ) ((53382257 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1880960 21 (1371480951 / 1000000) (171435119 / 125000) (722364641 / 50000000)
      (1444729287 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1880960 (-92) := (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1444 233 654 (266614803 / 100000) (53382257 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1444, right1444]
  decide +kernel

private theorem cell1885191 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((53382257 / 20000 : ℚ) : ℝ) ((267188761 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1885191 21 (686511289 / 500000) (1373022579 / 1000000) (1444953967 / 100000000)
      (361238493 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1885191 (-14) := (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1444 233 654 (53382257 / 20000) (267188761 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1444, right1444]
  decide +kernel

/-- The fixed cuts on row 25 cover the closed interval from
2649.93954 to 2671.88761. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1857919 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2649.93954 2671.88761 := by
  have h := cell1857919 hrh
  have h := h.join (cell1862659 hrh)
  have h := h.join (cell1867302 hrh)
  have h := h.join (cell1872047 hrh)
  have h := h.join (cell1876595 hrh)
  have h := h.join (cell1880960 hrh)
  have h := h.join (cell1885191 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
