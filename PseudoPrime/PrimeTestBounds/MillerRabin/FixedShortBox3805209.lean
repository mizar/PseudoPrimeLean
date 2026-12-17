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

/-! # Fixed cuts from 3805209 to 3975963 on row 33 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1515 :
    midRow33.midSum true 1210 305 = 177399040160765465103858752995693713578423948748 := by
  decide +kernel

private theorem right1515 :
    midRow33.midSum false 1516 583 = -22454618600285794962232442845927292157751633772 := by
  decide +kernel

private theorem cell3805209 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((94499537 / 25000 : ℚ) : ℝ) ((378424311 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3805209 22 (1950694491 / 1000000) (487673623 / 250000) (303037629 / 20000000)
      (30303763 / 2000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3805209 (85) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1515 304 583 (94499537 / 25000) (378424311 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1515, right1515]
  decide +kernel

private theorem cell3813862 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((378424311 / 100000 : ℚ) : ℝ) ((75772779 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3813862 22 (48822779 / 25000) (1952911161 / 1000000) (757707643 / 50000000)
      (1515415291 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3813862 (135) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1515 304 583 (378424311 / 100000) (75772779 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1515, right1515]
  decide +kernel

private theorem cell3822798 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((75772779 / 20000 : ℚ) : ℝ) ((11854632 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 3822798 22 (244399711 / 125000) (1955197689 / 1000000) (303129863 / 20000000)
      (37891233 / 2500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3822798 (-131) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1515 304 583 (75772779 / 20000) (11854632 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1515, right1515]
  decide +kernel

private theorem cell3832656 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11854632 / 3125 : ℚ) : ℝ) ((189924089 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3832656 22 (1957717037 / 1000000) (978858519 / 500000) (1515906857 / 100000000)
      (757953431 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3832656 (-98) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1515 304 583 (11854632 / 3125) (189924089 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1515, right1515]
  decide +kernel

private theorem left1516 :
    midRow33.midSum true 1210 306 = 178129957338803605980837917488989978382150330256 := by
  exact ShortRow.mid_forward left1515 (k := 1515) (by decide) (by decide +kernel)

private theorem right1516 :
    midRow33.midSum false 1517 582 = -22210966238818715153132756030488191283460892392 := by
  exact ShortRow.mid_backward (k := 1516) (i := 582) right1515 (by decide +kernel)

private theorem cell3842845 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((189924089 / 50000 : ℚ) : ℝ) ((95091797 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3842845 22 (245039697 / 125000) (1960317577 / 1000000) (1516172351 / 100000000)
      (379043089 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3842845 (-105) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1516 305 582 (189924089 / 50000) (95091797 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1516, right1516]
  decide +kernel

private theorem cell3853436 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((95091797 / 25000 : ℚ) : ℝ) ((95224739 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3853436 22 (392603413 / 200000) (981508533 / 500000) (60657903 / 4000000)
      (75822379 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3853436 (-54) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1516 305 582 (95091797 / 25000) (95224739 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1516, right1516]
  decide +kernel

private theorem cell3864303 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((95224739 / 25000 : ℚ) : ℝ) ((15257743 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3864303 22 (39315661 / 20000) (1965783051 / 1000000) (758364593 / 50000000)
      (1516729191 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3864303 (-12) := (fixedShort_ticks_32 psiTick_after_31).2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1516 305 582 (95224739 / 25000) (15257743 / 4000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1516, right1516]
  decide +kernel

private theorem left1517 :
    midRow33.midSum true 1210 307 = 178858346901175637399723800213148872758611947740 := by
  exact ShortRow.mid_forward left1516 (k := 1516) (by decide) (by decide +kernel)

private theorem right1517 :
    midRow33.midSum false 1518 581 = -21968156441530016637239248084964560897026756412 := by
  exact ShortRow.mid_backward (k := 1517) (i := 581) right1516 (by decide +kernel)

private theorem cell3875449 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15257743 / 4000 : ℚ) : ℝ) ((191000013 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3875449 22 (1968616011 / 1000000) (492154003 / 250000) (758508603 / 50000000)
      (1517017211 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3875449 (31) := (fixedShort_ticks_32 psiTick_after_31).2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1517 306 581 (15257743 / 4000) (191000013 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1517, right1517]
  decide +kernel

private theorem cell3886853 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((191000013 / 50000 : ℚ) : ℝ) ((191285159 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3886853 22 (985755167 / 500000) (394302067 / 200000) (1517311037 / 100000000)
      (758655521 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3886853 (43) := (fixedShort_ticks_32 psiTick_after_31).2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1517 306 581 (191000013 / 50000) (191285159 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1517, right1517]
  decide +kernel

private theorem cell3898559 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((191285159 / 50000 : ℚ) : ℝ) ((191584471 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3898559 22 (493619223 / 250000) (1974476893 / 1000000) (1517611753 / 100000000)
      (758805879 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3898559 (-103) := (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1517 306 581 (191285159 / 50000) (191584471 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1517, right1517]
  decide +kernel

private theorem cell3910865 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((191584471 / 50000 : ℚ) : ℝ) ((191890381 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3910865 22 (395518141 / 200000) (988795353 / 500000) (1517926911 / 100000000)
      (379481729 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3910865 (-105) := (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1517 306 581 (191584471 / 50000) (191890381 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1517, right1517]
  decide +kernel

private theorem left1518 :
    midRow33.midSum true 1210 308 = 179584165142981259722963387964813854273685567648 := by
  exact ShortRow.mid_forward left1517 (k := 1517) (by decide) (by decide +kernel)

private theorem right1518 :
    midRow33.midSum false 1519 580 = -21726203776719799255022097936577896066012194516 := by
  exact ShortRow.mid_backward (k := 1518) (i := 580) right1517 (by decide +kernel)

private theorem cell3923462 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((191890381 / 50000 : ℚ) : ℝ) ((384391903 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3923462 22 (1980773081 / 1000000) (990386541 / 500000) (94890531 / 6250000)
      (1518248501 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3923462 (20) := (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1518 307 580 (191890381 / 50000) (384391903 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1518, right1518]
  decide +kernel

private theorem cell3936065 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((384391903 / 100000 : ℚ) : ℝ) ((96255449 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3936065 22 (247993983 / 125000) (396790373 / 200000) (1518569203 / 100000000)
      (189821151 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3936065 (-71) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1518 307 580 (384391903 / 100000) (96255449 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1518, right1518]
  decide +kernel

private theorem cell3949077 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((96255449 / 25000 : ℚ) : ℝ) ((385677817 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3949077 22 (248403559 / 125000) (1987228473 / 1000000) (1518899241 / 100000000)
      (759449623 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3949077 (-253) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1518 307 580 (96255449 / 25000) (385677817 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1518, right1518]
  decide +kernel

private theorem left1519 :
    midRow33.midSum true 1210 309 = 180307367984684969051500687863029970338808064240 := by
  exact ShortRow.mid_forward left1518 (k := 1518) (by decide) (by decide +kernel)

private theorem right1519 :
    midRow33.midSum false 1520 579 = -21485121282306751347046851349824143957368125092 := by
  exact ShortRow.mid_backward (k := 1519) (i := 579) right1518 (by decide +kernel)

private theorem cell3962651 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((385677817 / 100000 : ℚ) : ℝ) ((386320121 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3962651 22 (1990640851 / 1000000) (497660213 / 250000) (759621189 / 50000000)
      (1519242383 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3962651 (-42) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1519 308 579 (385677817 / 100000) (386320121 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1519, right1519]
  decide +kernel

private theorem cell3975963 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((386320121 / 100000 : ℚ) : ℝ) ((386962251 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3975963 22 (398796339 / 200000) (31155964 / 15625) (189947219 / 12500000)
      (1519577757 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3975963 (9) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1519 308 579 (386320121 / 100000) (386962251 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1519, right1519]
  decide +kernel

/-- The fixed cuts on row 33 cover the closed interval from
3779.98148 to 3869.62251. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3805209 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3779.98148 3869.62251 := by
  have h := cell3805209 hrh
  have h := h.join (cell3813862 hrh)
  have h := h.join (cell3822798 hrh)
  have h := h.join (cell3832656 hrh)
  have h := h.join (cell3842845 hrh)
  have h := h.join (cell3853436 hrh)
  have h := h.join (cell3864303 hrh)
  have h := h.join (cell3875449 hrh)
  have h := h.join (cell3886853 hrh)
  have h := h.join (cell3898559 hrh)
  have h := h.join (cell3910865 hrh)
  have h := h.join (cell3923462 hrh)
  have h := h.join (cell3936065 hrh)
  have h := h.join (cell3949077 hrh)
  have h := h.join (cell3962651 hrh)
  have h := h.join (cell3975963 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
