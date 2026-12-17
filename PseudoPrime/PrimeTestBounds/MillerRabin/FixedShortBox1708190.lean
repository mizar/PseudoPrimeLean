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

/-! # Fixed cuts from 1708190 to 1771582 on row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1435 :
    midRow25.midSum true 1210 225 = 101124853538111956772171306906642833704493291680 := by
  decide +kernel

private theorem right1435 :
    midRow25.midSum false 1436 663 = -15154772908339687380370599186341100797402849820 := by
  decide +kernel

private theorem cell1708190 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((127103087 / 50000 : ℚ) : ℝ) ((254462933 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1708190 21 (1306977429 / 1000000) (130697743 / 100000) (717547243 / 50000000)
      (1435094491 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1708190 (20) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1435 224 663 (127103087 / 50000) (254462933 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1435, right1435]
  decide +kernel

private theorem cell1711680 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((254462933 / 100000 : ℚ) : ℝ) ((254733433 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1711680 21 (1308311889 / 1000000) (130831189 / 100000) (358824647 / 25000000)
      (1435298593 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1711680 (-6) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1435 224 663 (254462933 / 100000) (254733433 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1435, right1435]
  decide +kernel

private theorem cell1715361 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((254733433 / 100000 : ℚ) : ℝ) ((1593753 / 625 : ℚ) : ℝ) := by
  have h :=
    cut_window 1715361 21 (327429477 / 250000) (1309717909 / 1000000) (1435513409 / 100000000)
      (717756707 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1715361 (141) := (fixedShort_ticks_14 psiTick_after_13).2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1435 224 663 (254733433 / 100000) (1593753 / 625) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1435, right1435]
  decide +kernel

private theorem cell1718999 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1593753 / 625 : ℚ) : ℝ) ((255286483 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1718999 21 (1311106021 / 1000000) (655553011 / 500000) (358931317 / 25000000)
      (1435725273 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1718999 (58) := (fixedShort_ticks_14 psiTick_after_13).2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1435 224 663 (1593753 / 625) (255286483 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1435, right1435]
  decide +kernel

private theorem cell1722900 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((255286483 / 100000 : ℚ) : ℝ) ((127788599 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1722900 21 (1312592853 / 1000000) (656296427 / 500000) (287190389 / 20000000)
      (28719039 / 2000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1722900 (120) := (fixedShort_ticks_14 psiTick_after_13).2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1435 224 663 (255286483 / 100000) (127788599 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1435, right1435]
  decide +kernel

private theorem left1436 :
    midRow25.midSum true 1210 226 = 101614847982412120548152426398997048545604243956 := by
  exact ShortRow.mid_forward left1435 (k := 1435) (by decide) (by decide +kernel)

private theorem right1436 :
    midRow25.midSum false 1437 662 = -14991428179889546901845590777336626661896657584 := by
  exact ShortRow.mid_backward (k := 1436) (i := 662) right1435 (by decide +kernel)

private theorem cell1726869 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((127788599 / 50000 : ℚ) : ℝ) ((255866997 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1726869 21 (1314103877 / 1000000) (657051939 / 500000) (44880689 / 3125000)
      (1436182053 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1726869 (234) := (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1436 225 662 (127788599 / 50000) (255866997 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1436, right1436]
  decide +kernel

private theorem cell1730831 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((255866997 / 100000 : ℚ) : ℝ) ((128082423 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1730831 21 (164451313 / 125000) (263122101 / 200000) (1436411217 / 100000000)
      (718205611 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1730831 (253) := (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1436 225 662 (255866997 / 100000) (128082423 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1436, right1436]
  decide +kernel

private theorem cell1734907 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((128082423 / 50000 : ℚ) : ℝ) ((64117593 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1734907 21 (329289671 / 250000) (263431737 / 200000) (718323217 / 50000000)
      (1436646439 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1734907 (272) := (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1436 225 662 (128082423 / 50000) (64117593 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1436, right1436]
  decide +kernel

private theorem cell1739093 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((64117593 / 25000 : ℚ) : ℝ) ((32097553 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1739093 21 (1318746753 / 1000000) (659373377 / 500000) (57475497 / 4000000)
      (143688743 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1739093 (319) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1436 225 662 (64117593 / 25000) (32097553 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1436, right1436]
  decide +kernel

private theorem left1437 :
    midRow25.midSum true 1210 227 = 102103170808289115622673630917431856935771485356 := by
  exact ShortRow.mid_forward left1436 (k := 1436) (by decide) (by decide +kernel)

private theorem right1437 :
    midRow25.midSum false 1438 661 = -14828640683065077523535074063958701691102717548 := by
  exact ShortRow.mid_backward (k := 1437) (i := 661) right1436 (by decide +kernel)

private theorem cell1743347 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32097553 / 12500 : ℚ) : ℝ) ((128547173 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1743347 21 (1320358663 / 1000000) (165044833 / 125000) (179641467 / 12500000)
      (1437131741 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1743347 (368) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1437 226 661 (32097553 / 12500) (128547173 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1437, right1437]
  decide +kernel

private theorem cell1747658 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((128547173 / 50000 : ℚ) : ℝ) ((257428769 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1747658 21 (660995083 / 500000) (1321990167 / 1000000) (718689357 / 50000000)
      (1437378719 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1747658 (242) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1437 226 661 (128547173 / 50000) (257428769 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1437, right1437]
  decide +kernel

private theorem cell1752258 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((257428769 / 100000 : ℚ) : ℝ) ((128893593 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1752258 21 (165466103 / 125000) (52949153 / 40000) (1437641577 / 100000000)
      (718820791 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1752258 (79) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1437 226 661 (257428769 / 100000) (128893593 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1437, right1437]
  decide +kernel

private theorem cell1757194 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((128893593 / 50000 : ℚ) : ℝ) ((258149671 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1757194 21 (1325591943 / 1000000) (165698993 / 125000) (11503383 / 800000)
      (4493509 / 312500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1757194 (115) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1437 226 661 (128893593 / 50000) (258149671 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1437, right1437]
  decide +kernel

private theorem left1438 :
    midRow25.midSum true 1210 228 = 102589792945526588210018937252090262612558742808 := by
  exact ShortRow.mid_forward left1437 (k := 1437) (by decide) (by decide +kernel)

private theorem right1438 :
    midRow25.midSum false 1439 660 = -14666420107938397156612968934625458553110990300 := by
  exact ShortRow.mid_backward (k := 1438) (i := 660) right1437 (by decide +kernel)

private theorem cell1762193 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((258149671 / 100000 : ℚ) : ℝ) ((129243513 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1762193 21 (82967261 / 62500) (1327476177 / 1000000) (1438206959 / 100000000)
      (359551741 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1762193 (441) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1438 227 660 (258149671 / 100000) (129243513 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1438, right1438]
  decide +kernel

private theorem cell1766852 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((129243513 / 50000 : ℚ) : ℝ) ((258829117 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1766852 21 (332307463 / 250000) (1329229853 / 1000000) (1438470997 / 100000000)
      (719235501 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1766852 (450) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1438 227 660 (129243513 / 50000) (258829117 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1438, right1438]
  decide +kernel

private theorem cell1771582 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((258829117 / 100000 : ℚ) : ℝ) ((32397593 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1771582 21 (83187993 / 62500) (1331007889 / 1000000) (1438738347 / 100000000)
      (89921147 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1771582 (402) :=
    (fixedShort_ticks_14 psiTick_after_13).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_25_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_25_prefix le_rfl)) h
      hz 1438 227 660 (258829117 / 100000) (32397593 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1438, right1438]
  decide +kernel

/-- The fixed cuts on row 25 cover the closed interval from
2542.06174 to 2591.80744. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1708190 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2542.06174 2591.80744 := by
  have h := cell1708190 hrh
  have h := h.join (cell1711680 hrh)
  have h := h.join (cell1715361 hrh)
  have h := h.join (cell1718999 hrh)
  have h := h.join (cell1722900 hrh)
  have h := h.join (cell1726869 hrh)
  have h := h.join (cell1730831 hrh)
  have h := h.join (cell1734907 hrh)
  have h := h.join (cell1739093 hrh)
  have h := h.join (cell1743347 hrh)
  have h := h.join (cell1747658 hrh)
  have h := h.join (cell1752258 hrh)
  have h := h.join (cell1757194 hrh)
  have h := h.join (cell1762193 hrh)
  have h := h.join (cell1766852 hrh)
  have h := h.join (cell1771582 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
