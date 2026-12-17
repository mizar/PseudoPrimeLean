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

/-! # Fixed cuts from 3446703 to 3598820 on row 32 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1505 :
    midRow32.midSum true 1210 295 = 166276628192579788632091119915012076083318526748 := by
  decide +kernel

private theorem right1505 :
    midRow32.midSum false 1506 593 = -21384374088658453515333522278870162805128149456 := by
  decide +kernel

private theorem cell3446703 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44986763 / 12500 : ℚ) : ℝ) ((360367113 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3446703 22 (1856529827 / 1000000) (464132457 / 250000) (301058573 / 20000000)
      (150529287 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3446703 (-573) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1505 294 593 (44986763 / 12500) (360367113 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1505, right1505]
  decide +kernel

private theorem cell3455844 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((360367113 / 100000 : ℚ) : ℝ) ((180427833 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3455844 22 (58093439 / 31250) (1858990049 / 1000000) (376389431 / 25000000)
      (1505557729 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3455844 (-530) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1505 294 593 (360367113 / 100000) (180427833 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1505, right1505]
  decide +kernel

private theorem cell3465298 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((180427833 / 50000 : ℚ) : ℝ) ((90335753 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3465298 22 (186153109 / 100000) (1861531091 / 1000000) (376457729 / 25000000)
      (1505830921 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3465298 (-324) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1505 294 593 (180427833 / 50000) (90335753 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1505, right1505]
  decide +kernel

private theorem left1506 :
    midRow32.midSum true 1210 296 = 166971998100893359378509191161070559238690985900 := by
  exact ShortRow.mid_forward left1505 (k := 1505) (by decide) (by decide +kernel)

private theorem right1506 :
    midRow32.midSum false 1507 592 = -21152570823298231433029041665379314166724917824 := by
  exact ShortRow.mid_backward (k := 1506) (i := 592) right1505 (by decide +kernel)

private theorem cell3474742 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((90335753 / 25000 : ℚ) : ℝ) ((180926227 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3474742 22 (372813197 / 200000) (932032993 / 500000) (376525769 / 25000000)
      (1506103081 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3474742 (-363) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1506 295 592 (90335753 / 25000) (180926227 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1506, right1506]
  decide +kernel

private theorem cell3484627 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((180926227 / 50000 : ℚ) : ℝ) ((90588033 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3484627 22 (466678891 / 250000) (373343113 / 200000) (753193577 / 50000000)
      (1506387159 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3484627 (-86) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1506 295 592 (180926227 / 50000) (90588033 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1506, right1506]
  decide +kernel

private theorem cell3494337 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((90588033 / 25000 : ℚ) : ℝ) ((181428459 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3494337 22 (93465729 / 50000) (1869314581 / 1000000) (1506665419 / 100000000)
      (94166589 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3494337 (27) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1506 295 592 (90588033 / 25000) (181428459 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1506, right1506]
  decide +kernel

private theorem cell3504159 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((181428459 / 50000 : ℚ) : ℝ) ((363373469 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3504159 22 (935969951 / 500000) (1871939903 / 1000000) (376736527 / 25000000)
      (1506946113 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3504159 (62) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1506 295 592 (181428459 / 50000) (363373469 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1506, right1506]
  decide +kernel

private theorem left1507 :
    midRow32.midSum true 1210 297 = 167664967985413783389513340060119761829018494848 := by
  exact ShortRow.mid_forward left1506 (k := 1506) (by decide) (by decide +kernel)

private theorem right1507 :
    midRow32.midSum false 1508 591 = -20921567591475491298466667561701542262768558404 := by
  exact ShortRow.mid_backward (k := 1507) (i := 591) right1506 (by decide +kernel)

private theorem cell3514225 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((363373469 / 100000 : ℚ) : ℝ) ((90975619 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3514225 22 (1874626629 / 1000000) (187462663 / 100000) (301446591 / 20000000)
      (4710103 / 312500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3514225 (81) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1507 296 591 (363373469 / 100000) (90975619 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1507, right1507]
  decide +kernel

private theorem cell3524549 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((90975619 / 25000 : ℚ) : ℝ) ((91107379 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3524549 22 (75095129 / 40000) (938689113 / 500000) (753763151 / 50000000)
      (1507526307 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3524549 (237) := (fixedShort_ticks_30 psiTick_after_29).2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1507 296 591 (90975619 / 25000) (91107379 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1507, right1507]
  decide +kernel

private theorem cell3534849 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((91107379 / 25000 : ℚ) : ℝ) ((182479713 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3534849 22 (1880119411 / 1000000) (470029853 / 250000) (11779829 / 781250)
      (1507818117 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3534849 (330) := (fixedShort_ticks_30 psiTick_after_29).2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1507 296 591 (91107379 / 25000) (182479713 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1507, right1507]
  decide +kernel

private theorem left1508 :
    midRow32.midSum true 1210 298 = 168355496313493242375754077800292017482558834816 := by
  exact ShortRow.mid_forward left1507 (k := 1507) (by decide) (by decide +kernel)

private theorem right1508 :
    midRow32.midSum false 1509 590 = -20691378237406172506394220793488559784448800240 := by
  exact ShortRow.mid_backward (k := 1508) (i := 590) right1507 (by decide +kernel)

private theorem cell3545220 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((182479713 / 50000 : ℚ) : ℝ) ((182743457 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3545220 22 (94143773 / 50000) (1882875461 / 1000000) (60324443 / 4000000)
      (37702777 / 2500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3545220 (464) := (fixedShort_ticks_30 psiTick_after_29).2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1508 297 590 (182479713 / 50000) (182743457 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1508, right1508]
  decide +kernel

private theorem cell3555560 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((182743457 / 50000 : ℚ) : ℝ) ((183010163 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3555560 22 (1885619261 / 1000000) (942809631 / 500000) (1508402311 / 100000000)
      (377100579 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3555560 (500) := (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1508 297 590 (182743457 / 50000) (183010163 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1508, right1508]
  decide +kernel

private theorem cell3566030 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((183010163 / 50000 : ℚ) : ℝ) ((183284877 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3566030 22 (1888393497 / 1000000) (944196749 / 500000) (1508696347 / 100000000)
      (47146761 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3566030 (419) := (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1508 297 590 (183010163 / 50000) (183284877 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1508, right1508]
  decide +kernel

private theorem cell3576831 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((183284877 / 50000 : ℚ) : ℝ) ((91780901 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3576831 22 (1891251173 / 1000000) (945625587 / 500000) (60359951 / 4000000)
      (75449939 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3576831 (445) := (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1508 297 590 (183284877 / 50000) (91780901 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1508, right1508]
  decide +kernel

private theorem left1509 :
    midRow32.midSum true 1210 299 = 169043541196419828933046137015887804989035331144 := by
  exact ShortRow.mid_forward left1508 (k := 1508) (by decide) (by decide +kernel)

private theorem right1509 :
    midRow32.midSum false 1510 589 = -20462015066166118630743519063634192560704756884 := by
  exact ShortRow.mid_backward (k := 1509) (i := 589) right1508 (by decide +kernel)

private theorem cell3587736 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((91780901 / 25000 : ℚ) : ℝ) ((367685719 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3587736 22 (1894131991 / 1000000) (236766499 / 125000) (150930319 / 10000000)
      (301860639 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3587736 (417) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1509 298 589 (91780901 / 25000) (367685719 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1509, right1509]
  decide +kernel

private theorem cell3598820 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((367685719 / 100000 : ℚ) : ℝ) ((92061973 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3598820 22 (1897055613 / 1000000) (948527807 / 500000) (301922331 / 20000000)
      (75480583 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3598820 (459) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1509 298 589 (367685719 / 100000) (92061973 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1509, right1509]
  decide +kernel

/-- The fixed cuts on row 32 cover the closed interval from
3598.94104 to 3682.47892. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3446703 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3598.94104 3682.47892 := by
  have h := cell3446703 hrh
  have h := h.join (cell3455844 hrh)
  have h := h.join (cell3465298 hrh)
  have h := h.join (cell3474742 hrh)
  have h := h.join (cell3484627 hrh)
  have h := h.join (cell3494337 hrh)
  have h := h.join (cell3504159 hrh)
  have h := h.join (cell3514225 hrh)
  have h := h.join (cell3524549 hrh)
  have h := h.join (cell3534849 hrh)
  have h := h.join (cell3545220 hrh)
  have h := h.join (cell3555560 hrh)
  have h := h.join (cell3566030 hrh)
  have h := h.join (cell3576831 hrh)
  have h := h.join (cell3587736 hrh)
  have h := h.join (cell3598820 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
