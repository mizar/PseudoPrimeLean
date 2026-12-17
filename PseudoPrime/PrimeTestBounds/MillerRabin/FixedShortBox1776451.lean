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

/-! # Fixed cuts from 1776451 to 1853277 on row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1439 :
    midRow25.midSum true 1210 229 = 103074685074479041839377703027425918390274223680 := by
  decide +kernel

private theorem right1439 :
    midRow25.midSum false 1440 659 = -14504774555589494723848646587702290341144762104 := by
  decide +kernel

private theorem cell1776451 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32397593 / 12500 : ℚ) : ℝ) ((51908067 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1776451 21 (666417849 / 500000) (1332835699 / 1000000) (1439012809 / 100000000)
      (719506407 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1776451 (363) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1439 228 659 (32397593 / 12500) (51908067 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1439, right1439]
  decide +kernel

private theorem cell1781438 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((51908067 / 20000 : ℚ) : ℝ) ((259908159 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1781438 21 (133470521 / 100000) (1334705211 / 1000000) (179911643 / 12500000)
      (1439293149 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1781438 (314) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1439 228 659 (51908067 / 20000) (259908159 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1439, right1439]
  decide +kernel

private theorem cell1786545 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((259908159 / 100000 : ℚ) : ℝ) ((52055551 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1786545 21 (668308499 / 500000) (1336616999 / 1000000) (359894853 / 25000000)
      (1439579417 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1786545 (322) := (fixedShort_ticks_15 psiTick_after_14).2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1439 228 659 (259908159 / 100000) (52055551 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1439, right1439]
  decide +kernel

private theorem cell1791685 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52055551 / 20000 : ℚ) : ℝ) ((32580229 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1791685 21 (1338538381 / 1000000) (669269191 / 500000) (287973341 / 20000000)
      (143986671 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1791685 (397) := (fixedShort_ticks_15 psiTick_after_14).2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1439 228 659 (52055551 / 20000) (32580229 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1439, right1439]
  decide +kernel

private theorem left1440 :
    midRow25.midSum true 1210 230 = 103557805678582066331364913213640309454043195768 := by
  exact ShortRow.mid_forward left1439 (k := 1439) (by decide) (by decide +kernel)

private theorem right1440 :
    midRow25.midSum false 1441 658 = -14343719503565645628156043291558341599756382844 := by
  exact ShortRow.mid_backward (k := 1440) (i := 658) right1439 (by decide +kernel)

private theorem cell1796755 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32580229 / 12500 : ℚ) : ℝ) ((52202367 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1796755 21 (13404309 / 10000) (1340430901 / 1000000) (1440149279 / 100000000)
      (360037321 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1796755 (343) := (fixedShort_ticks_15 psiTick_after_14).2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1440 229 658 (32580229 / 12500) (52202367 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1440, right1440]
  decide +kernel

private theorem cell1801915 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52202367 / 20000 : ℚ) : ℝ) ((261393809 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1801915 21 (53694171 / 40000) (335588569 / 250000) (360109013 / 25000000)
      (1440436057 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1801915 (217) := (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1440 229 658 (52202367 / 20000) (261393809 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1440, right1440]
  decide +kernel

private theorem cell1807250 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((261393809 / 100000 : ℚ) : ℝ) ((654441 / 250 : ℚ) : ℝ) := by
  have h :=
    cut_window 1807250 21 (672169993 / 500000) (1344339987 / 1000000) (1440731689 / 100000000)
      (720365847 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1807250 (199) := (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1440 229 658 (261393809 / 100000) (654441 / 250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1440, right1440]
  decide +kernel

private theorem left1441 :
    midRow25.midSum true 1210 231 = 104039128046027939017663481196260754749532315972 := by
  exact ShortRow.mid_forward left1440 (k := 1440) (by decide) (by decide +kernel)

private theorem right1441 :
    midRow25.midSum false 1442 657 = -14183265561464245234966431654725222845112617696 := by
  exact ShortRow.mid_backward (k := 1441) (i := 657) right1440 (by decide +kernel)

private theorem cell1812602 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((654441 / 250 : ℚ) : ℝ) ((262160633 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1812602 21 (1346329083 / 1000000) (336582271 / 250000) (1441027391 / 100000000)
      (360256849 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1812602 (160) := (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1441 230 657 (654441 / 250) (262160633 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1441, right1441]
  decide +kernel

private theorem cell1817984 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((262160633 / 100000 : ℚ) : ℝ) ((131263483 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1817984 21 (1348326369 / 1000000) (134832637 / 100000) (1441323873 / 100000000)
      (720661939 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1817984 (315) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1441 230 657 (262160633 / 100000) (131263483 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1441, right1441]
  decide +kernel

private theorem cell1823123 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((131263483 / 50000 : ℚ) : ℝ) ((32861003 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1823123 21 (1350230721 / 1000000) (675115361 / 500000) (28832123 / 2000000)
      (288321231 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1823123 (330) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1441 230 657 (131263483 / 50000) (32861003 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1441, right1441]
  decide +kernel

private theorem cell1828195 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32861003 / 12500 : ℚ) : ℝ) ((263257773 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1828195 21 (676053807 / 500000) (270421523 / 200000) (1441883967 / 100000000)
      (360470993 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1828195 (189) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1441 230 657 (32861003 / 12500) (263257773 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1441, right1441]
  decide +kernel

private theorem left1442 :
    midRow25.midSum true 1210 232 = 104518616943135056345395355653106400517441080128 := by
  exact ShortRow.mid_forward left1441 (k := 1441) (by decide) (by decide +kernel)

private theorem right1442 :
    midRow25.midSum false 1443 656 = -14023422801710651494334296919366185731280849020 := by
  exact ShortRow.mid_backward (k := 1442) (i := 656) right1441 (by decide +kernel)

private theorem cell1833396 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((263257773 / 100000 : ℚ) : ℝ) ((263633187 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1833396 21 (1354029541 / 1000000) (677014771 / 500000) (360542013 / 25000000)
      (1442168057 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1833396 (68) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1442 231 656 (263257773 / 100000) (263633187 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1442, right1442]
  decide +kernel

private theorem cell1838685 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((263633187 / 100000 : ℚ) : ℝ) ((263981103 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1838685 21 (677990597 / 500000) (271196239 / 200000) (721228059 / 50000000)
      (1442456123 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1838685 (288) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1442 231 656 (263633187 / 100000) (263981103 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1442, right1442]
  decide +kernel

private theorem cell1843593 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((263981103 / 100000 : ℚ) : ℝ) ((66081687 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1843593 21 (339447437 / 250000) (1357789749 / 1000000) (360680673 / 25000000)
      (1442722697 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1843593 (237) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1442 231 656 (263981103 / 100000) (66081687 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1442, right1442]
  decide +kernel

private theorem cell1848476 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((66081687 / 25000 : ℚ) : ℝ) ((66166549 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1848476 21 (1359586701 / 1000000) (679793351 / 500000) (288597441 / 20000000)
      (144298721 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1848476 (220) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1442 231 656 (66081687 / 25000) (66166549 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1442, right1442]
  decide +kernel

private theorem left1443 :
    midRow25.midSum true 1210 233 = 104996241895006245707227705325266630176505883688 := by
  exact ShortRow.mid_forward left1442 (k := 1442) (by decide) (by decide +kernel)

private theorem right1443 :
    midRow25.midSum false 1444 655 = -13864201382603921924521463929506801308796615016 := by
  exact ShortRow.mid_backward (k := 1443) (i := 655) right1442 (by decide +kernel)

private theorem cell1853277 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((66166549 / 25000 : ℚ) : ℝ) ((132496977 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1853277 21 (1361351167 / 1000000) (21271112 / 15625) (360811649 / 25000000)
      (1443246601 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1853277 (254) :=
    (fixedShort_ticks_15 psiTick_after_14).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1443 232 655 (66166549 / 25000) (132496977 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1443, right1443]
  decide +kernel

/-- The fixed cuts on row 25 cover the closed interval from
2591.80744 to 2649.93954. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1776451 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2591.80744 2649.93954 := by
  have h := cell1776451 hrh
  have h := h.join (cell1781438 hrh)
  have h := h.join (cell1786545 hrh)
  have h := h.join (cell1791685 hrh)
  have h := h.join (cell1796755 hrh)
  have h := h.join (cell1801915 hrh)
  have h := h.join (cell1807250 hrh)
  have h := h.join (cell1812602 hrh)
  have h := h.join (cell1817984 hrh)
  have h := h.join (cell1823123 hrh)
  have h := h.join (cell1828195 hrh)
  have h := h.join (cell1833396 hrh)
  have h := h.join (cell1838685 hrh)
  have h := h.join (cell1843593 hrh)
  have h := h.join (cell1848476 hrh)
  have h := h.join (cell1853277 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
