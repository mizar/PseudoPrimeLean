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

/-! # Fixed cuts from 2665388 to 2789333 on row 29 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1479 :
    midRow29.midSum true 1210 269 = 138157634681048183658095044554493810925894567944 := by
  decide +kernel

private theorem right1479 :
    midRow29.midSum false 1480 619 = -17649425315641459390650500627957994051852324188 := by
  decide +kernel

private theorem cell2665388 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((316836289 / 100000 : ℚ) : ℝ) ((158682091 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2665388 21 (408150401 / 250000) (326520321 / 200000) (1479586017 / 100000000)
      (739793011 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2665388 (-203) := (fixedShort_ticks_24 psiTick_after_23).2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1479 268 619 (316836289 / 100000) (158682091 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1479, right1479]
  decide +kernel

private theorem cell2674359 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((158682091 / 50000 : ℚ) : ℝ) ((317862621 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2674359 21 (25552293 / 15625) (1635346753 / 1000000) (739961013 / 50000000)
      (1479922031 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2674359 (126) := (fixedShort_ticks_24 psiTick_after_23).2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1479 268 619 (158682091 / 50000) (317862621 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1479, right1479]
  decide +kernel

private theorem left1480 :
    midRow29.midSum true 1210 270 = 138747676831231489591093969520392237004196270640 := by
  exact ShortRow.mid_forward left1479 (k := 1479) (by decide) (by decide +kernel)

private theorem right1480 :
    midRow29.midSum false 1481 618 = -17452729724014695632156817365766724857146851372 := by
  exact ShortRow.mid_backward (k := 1480) (i := 618) right1479 (by decide +kernel)

private theorem cell2682843 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((317862621 / 100000 : ℚ) : ℝ) ((318363833 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2682843 21 (1637938643 / 1000000) (409484661 / 250000) (1480238759 / 100000000)
      (370059691 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2682843 (105) := (fixedShort_ticks_24 psiTick_after_23).2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1480 269 618 (317862621 / 100000) (318363833 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1480, right1480]
  decide +kernel

private theorem cell2691388 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((318363833 / 100000 : ℚ) : ℝ) ((12755001 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2691388 21 (1640545031 / 1000000) (205068129 / 125000) (740278379 / 50000000)
      (1480556763 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2691388 (-5) := (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1480 269 618 (318363833 / 100000) (12755001 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1480, right1480]
  decide +kernel

private theorem cell2700117 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12755001 / 4000 : ℚ) : ℝ) ((159695719 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2700117 21 (821601637 / 500000) (65728131 / 40000) (370220141 / 25000000)
      (1480880569 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2700117 (-81) := (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1480 269 618 (12755001 / 4000) (159695719 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1480, right1480]
  decide +kernel

private theorem left1481 :
    midRow29.midSum true 1210 271 = 139335506079282553685368307180803364632206761032 := by
  exact ShortRow.mid_forward left1480 (k := 1480) (by decide) (by decide +kernel)

private theorem right1481 :
    midRow29.midSum false 1482 617 = -17256773458622900114553441869218786400938804468 := by
  exact ShortRow.mid_backward (k := 1481) (i := 617) right1480 (by decide +kernel)

private theorem cell2708950 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((159695719 / 50000 : ℚ) : ℝ) ((319911743 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2708950 21 (1645888817 / 1000000) (822944409 / 500000) (370301791 / 25000000)
      (1481207169 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2708950 (-159) := (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1481 270 617 (159695719 / 50000) (319911743 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1481, right1481]
  decide +kernel

private theorem cell2717864 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((319911743 / 100000 : ℚ) : ℝ) ((64085777 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2717864 21 (206074319 / 125000) (1648594553 / 1000000) (1481535681 / 100000000)
      (740767843 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2717864 (-179) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1481 270 617 (319911743 / 100000) (64085777 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1481, right1481]
  decide +kernel

private theorem cell2726738 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((64085777 / 20000 : ℚ) : ℝ) ((320925939 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2726738 21 (1651283743 / 1000000) (51602617 / 31250) (185232707 / 12500000)
      (1481861661 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2726738 (-36) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1481 270 617 (64085777 / 20000) (320925939 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1481, right1481]
  decide +kernel

private theorem left1482 :
    midRow29.midSum true 1210 272 = 139921080364967161831823077754749964902555761596 := by
  exact ShortRow.mid_forward left1481 (k := 1481) (by decide) (by decide +kernel)

private theorem right1482 :
    midRow29.midSum false 1483 616 = -17061568872996557358731318680501501328468315416 := by
  exact ShortRow.mid_backward (k := 1482) (i := 616) right1481 (by decide +kernel)

private theorem cell2735281 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((320925939 / 100000 : ℚ) : ℝ) ((321409013 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2735281 21 (330773699 / 200000) (103366781 / 62500) (1482174471 / 100000000)
      (370543619 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2735281 (31) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1482 271 616 (320925939 / 100000) (321409013 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1482, right1482]
  decide +kernel

private theorem cell2743597 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((321409013 / 100000 : ℚ) : ℝ) ((40235641 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2743597 21 (414095173 / 250000) (1656380693 / 1000000) (1482478037 / 100000000)
      (741239021 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2743597 (13) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1482 271 616 (321409013 / 100000) (40235641 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1482, right1482]
  decide +kernel

private theorem cell2751805 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40235641 / 12500 : ℚ) : ℝ) ((64467577 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2751805 21 (1658856533 / 1000000) (829428267 / 500000) (1482776759 / 100000000)
      (370694191 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2751805 (157) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1482 271 616 (40235641 / 12500) (64467577 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1482, right1482]
  decide +kernel

private theorem left1483 :
    midRow29.midSum true 1210 273 = 140504362311886443882341552215748992069604712744 := by
  exact ShortRow.mid_forward left1482 (k := 1482) (by decide) (by decide +kernel)

private theorem right1483 :
    midRow29.midSum false 1484 615 = -16867128425935290721269074018020424288827937632 := by
  exact ShortRow.mid_backward (k := 1483) (i := 615) right1482 (by decide +kernel)

private theorem cell2759622 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((64467577 / 20000 : ℚ) : ℝ) ((161389201 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2759622 21 (415302751 / 250000) (332242201 / 200000) (59322417 / 4000000)
      (148306043 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2759622 (176) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1483 272 615 (64467577 / 20000) (161389201 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1483, right1483]
  decide +kernel

private theorem cell2767238 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((161389201 / 50000 : ℚ) : ℝ) ((64643539 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2767238 21 (51984429 / 31250) (1663501729 / 1000000) (185417003 / 12500000)
      (1483336029 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2767238 (69) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1483 272 615 (161389201 / 50000) (64643539 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1483, right1483]
  decide +kernel

private theorem cell2774844 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((64643539 / 20000 : ℚ) : ℝ) ((323644187 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2774844 21 (16657863 / 10000) (1665786301 / 1000000) (741805253 / 50000000)
      (1483610511 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2774844 (75) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1483 272 615 (64643539 / 20000) (323644187 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1483, right1483]
  decide +kernel

private theorem cell2782238 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((323644187 / 100000 : ℚ) : ℝ) ((324052929 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2782238 21 (417001049 / 250000) (1668004197 / 1000000) (1483876617 / 100000000)
      (741938311 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2782238 (127) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1483 272 615 (323644187 / 100000) (324052929 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1483, right1483]
  decide +kernel

private theorem left1484 :
    midRow29.midSum true 1210 274 = 141085314225599288130949710631074993396645848012 := by
  exact ShortRow.mid_forward left1483 (k := 1483) (by decide) (by decide +kernel)

private theorem right1484 :
    midRow29.midSum false 1485 614 = -16673464500141214125318252411360049741533306236 := by
  exact ShortRow.mid_backward (k := 1484) (i := 614) right1483 (by decide +kernel)

private theorem cell2789333 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((324052929 / 100000 : ℚ) : ℝ) ((324443779 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2789333 21 (334025927 / 200000) (417532409 / 250000) (1484131303 / 100000000)
      (371032827 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2789333 (176) :=
    (fixedShort_ticks_24 psiTick_after_23).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1484 273 614 (324052929 / 100000) (324443779 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1484, right1484]
  decide +kernel

/-- The fixed cuts on row 29 cover the closed interval from
3168.36289 to 3244.43779. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2665388 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3168.36289 3244.43779 := by
  have h := cell2665388 hrh
  have h := h.join (cell2674359 hrh)
  have h := h.join (cell2682843 hrh)
  have h := h.join (cell2691388 hrh)
  have h := h.join (cell2700117 hrh)
  have h := h.join (cell2708950 hrh)
  have h := h.join (cell2717864 hrh)
  have h := h.join (cell2726738 hrh)
  have h := h.join (cell2735281 hrh)
  have h := h.join (cell2743597 hrh)
  have h := h.join (cell2751805 hrh)
  have h := h.join (cell2759622 hrh)
  have h := h.join (cell2767238 hrh)
  have h := h.join (cell2774844 hrh)
  have h := h.join (cell2782238 hrh)
  have h := h.join (cell2789333 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
