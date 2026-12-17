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

/-! # Fixed cuts from 2304360 to 2397641 on row 28 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1465 :
    midRow28.midSum true 1210 255 = 126501618409254183059231098711016854669916065068 := by
  decide +kernel

private theorem right1465 :
    midRow28.midSum false 1466 633 = -17554068120226322970223665457941293559466101104 := by
  decide +kernel

private theorem cell2304360 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((73699761 / 25000 : ℚ) : ℝ) ((73783493 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2304360 21 (1518011857 / 1000000) (759005929 / 500000) (1465031351 / 100000000)
      (366257839 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2304360 (-262) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1465 254 633 (73699761 / 25000) (73783493 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1465, right1465]
  decide +kernel

private theorem cell2309651 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((73783493 / 25000 : ℚ) : ℝ) ((59095939 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2309651 21 (759876799 / 500000) (1519753599 / 1000000) (183157587 / 12500000)
      (1465260701 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2309651 (-222) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1465 254 633 (73783493 / 25000) (59095939 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1465, right1465]
  decide +kernel

private theorem cell2315118 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59095939 / 20000 : ℚ) : ℝ) ((59166629 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2315118 21 (760775591 / 500000) (1521551183 / 1000000) (1465497119 / 100000000)
      (366374281 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2315118 (-154) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1465 254 633 (59095939 / 20000) (59166629 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1465, right1465]
  decide +kernel

private theorem cell2320714 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59166629 / 20000 : ℚ) : ℝ) ((74046739 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2320714 21 (304677797 / 200000) (761694493 / 500000) (1465738543 / 100000000)
      (366434637 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2320714 (-16) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1465 254 633 (59166629 / 20000) (74046739 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1465, right1465]
  decide +kernel

private theorem cell2326322 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((74046739 / 25000 : ℚ) : ℝ) ((296540227 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2326322 21 (1525228507 / 1000000) (381307127 / 250000) (1465979901 / 100000000)
      (732989953 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2326322 (124) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1465 254 633 (74046739 / 25000) (296540227 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1465, right1465]
  decide +kernel

private theorem left1466 :
    midRow28.midSum true 1210 256 = 127070882806236092985946715387604669013789492852 := by
  exact ShortRow.mid_forward left1465 (k := 1465) (by decide) (by decide +kernel)

private theorem right1466 :
    midRow28.midSum false 1467 632 = -17364300051025432707703444507127697210517113652 := by
  exact ShortRow.mid_backward (k := 1466) (i := 632) right1465 (by decide +kernel)

private theorem cell2331929 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((296540227 / 100000 : ℚ) : ℝ) ((59380587 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2331929 21 (763532743 / 500000) (1527065487 / 1000000) (366555159 / 25000000)
      (1466220641 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2331929 (157) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1466 255 632 (296540227 / 100000) (59380587 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1466, right1466]
  decide +kernel

private theorem cell2337692 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59380587 / 20000 : ℚ) : ℝ) ((14864561 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2337692 21 (764475637 / 500000) (61158051 / 40000) (293293493 / 20000000)
      (146646747 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2337692 (23) := (fixedShort_ticks_21 psiTick_after_20).2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1466 255 632 (59380587 / 20000) (14864561 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1466, right1466]
  decide +kernel

private theorem cell2343870 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14864561 / 5000 : ℚ) : ℝ) ((74421463 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2343870 21 (38274257 / 25000) (1530970281 / 1000000) (733365697 / 50000000)
      (1466731399 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2343870 (83) := (fixedShort_ticks_21 psiTick_after_20).2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1466 255 632 (14864561 / 5000) (74421463 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1466, right1466]
  decide +kernel

private theorem cell2350157 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((74421463 / 25000 : ℚ) : ℝ) ((59614991 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2350157 21 (766511089 / 500000) (1533022179 / 1000000) (1466999267 / 100000000)
      (183374909 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2350157 (256) := (fixedShort_ticks_21 psiTick_after_20).2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1466 255 632 (74421463 / 25000) (59614991 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1466, right1466]
  decide +kernel

private theorem left1467 :
    midRow28.midSum true 1210 257 = 127638193923046245086487607886828510716398206064 := by
  exact ShortRow.mid_forward left1466 (k := 1466) (by decide) (by decide +kernel)

private theorem right1467 :
    midRow28.midSum false 1468 631 = -17175183100758059512356307623600110944348517420 := by
  exact ShortRow.mid_backward (k := 1467) (i := 631) right1466 (by decide +kernel)

private theorem cell2356364 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59614991 / 20000 : ℚ) : ℝ) ((298469839 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2356364 21 (383761319 / 250000) (1535045277 / 1000000) (1467263029 / 100000000)
      (733631517 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2356364 (304) := (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1467 256 631 (59614991 / 20000) (298469839 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1467, right1467]
  decide +kernel

private theorem cell2362672 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((298469839 / 100000 : ℚ) : ℝ) ((298878487 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2362672 21 (307419713 / 200000) (768549283 / 500000) (1467530371 / 100000000)
      (183441297 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2362672 (264) := (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1467 256 631 (298469839 / 100000) (298878487 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1467, right1467]
  decide +kernel

private theorem cell2369208 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((298878487 / 100000 : ℚ) : ℝ) ((149655457 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2369208 21 (76961159 / 50000) (1539223181 / 1000000) (733903313 / 50000000)
      (1467806631 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2369208 (115) := (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1467 256 631 (298878487 / 100000) (149655457 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1467, right1467]
  decide +kernel

private theorem left1468 :
    midRow28.midSum true 1210 258 = 128203517874109236694137055293023920941903096432 := by
  exact ShortRow.mid_forward left1467 (k := 1467) (by decide) (by decide +kernel)

private theorem right1468 :
    midRow28.midSum false 1469 630 = -16986728564616004249604634445426858291957746712 := by
  exact ShortRow.mid_backward (k := 1468) (i := 630) right1467 (by decide +kernel)

private theorem cell2376135 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((149655457 / 50000 : ℚ) : ℝ) ((299737157 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2376135 21 (1541471699 / 1000000) (15414717 / 10000) (58723943 / 4000000)
      (73404929 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2376135 (266) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1468 257 630 (149655457 / 50000) (299737157 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1468, right1468]
  decide +kernel

private theorem cell2382973 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((299737157 / 100000 : ℚ) : ℝ) ((300185639 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2382973 21 (385922029 / 250000) (1543688117 / 1000000) (73419297 / 5000000)
      (293677189 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2382973 (115) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1468 257 630 (299737157 / 100000) (300185639 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1468, right1468]
  decide +kernel

private theorem cell2390178 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((300185639 / 100000 : ℚ) : ℝ) ((150324731 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2390178 21 (1546020051 / 1000000) (386505013 / 250000) (1468687837 / 100000000)
      (734343921 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2390178 (26) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1468 257 630 (300185639 / 100000) (150324731 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1468, right1468]
  decide +kernel

private theorem cell2397641 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((150324731 / 50000 : ℚ) : ℝ) ((37638469 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2397641 21 (1548431787 / 1000000) (387107947 / 250000) (1468999587 / 100000000)
      (183624949 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2397641 (141) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1468 257 630 (150324731 / 50000) (37638469 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1468, right1468]
  decide +kernel

/-- The fixed cuts on row 28 cover the closed interval from
2947.99044 to 3011.07752. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2304360 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2947.99044 3011.07752 := by
  have h := cell2304360 hrh
  have h := h.join (cell2309651 hrh)
  have h := h.join (cell2315118 hrh)
  have h := h.join (cell2320714 hrh)
  have h := h.join (cell2326322 hrh)
  have h := h.join (cell2331929 hrh)
  have h := h.join (cell2337692 hrh)
  have h := h.join (cell2343870 hrh)
  have h := h.join (cell2350157 hrh)
  have h := h.join (cell2356364 hrh)
  have h := h.join (cell2362672 hrh)
  have h := h.join (cell2369208 hrh)
  have h := h.join (cell2376135 hrh)
  have h := h.join (cell2382973 hrh)
  have h := h.join (cell2390178 hrh)
  have h := h.join (cell2397641 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
