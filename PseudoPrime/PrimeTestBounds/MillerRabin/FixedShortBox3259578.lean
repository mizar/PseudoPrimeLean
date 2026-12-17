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

/-! # Fixed cuts from 3259578 to 3420246 on row 31 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1499 :
    midRow31.midSum true 1210 289 = 158286115176592733586105950802604293052024916916 := by
  decide +kernel

private theorem right1499 :
    midRow31.midSum false 1500 599 = -19488521849788919286308735937459495032325712764 := by
  decide +kernel

private theorem cell3259578 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((350069171 / 100000 : ℚ) : ℝ) ((43834349 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 3259578 22 (902715071 / 500000) (1805430143 / 1000000) (1499710827 / 100000000)
      (93731927 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3259578 (-340) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1499 288 599 (350069171 / 100000) (43834349 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1499, right1499]
  decide +kernel

private theorem left1500 :
    midRow31.midSum true 1210 290 = 158938380464210748516026124239422960150923029872 := by
  exact ShortRow.mid_forward left1499 (k := 1499) (by decide) (by decide +kernel)

private theorem right1500 :
    midRow31.midSum false 1501 598 = -19271085195554325144472808170974062046874841920 := by
  exact ShortRow.mid_backward (k := 1500) (i := 598) right1499 (by decide +kernel)

private theorem cell3270962 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((43834349 / 12500 : ℚ) : ℝ) ((175646849 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3270962 22 (904290053 / 500000) (1808580107 / 1000000) (750029733 / 50000000)
      (1500059471 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3270962 (-456) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1500 289 598 (43834349 / 12500) (175646849 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1500, right1500]
  decide +kernel

private theorem cell3282615 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((175646849 / 50000 : ℚ) : ℝ) ((175953477 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3282615 22 (1811798829 / 1000000) (181179883 / 100000) (1500415089 / 100000000)
      (750207547 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3282615 (-395) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1500 289 598 (175646849 / 50000) (175953477 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1500, right1500]
  decide +kernel

private theorem cell3294183 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((175953477 / 50000 : ℚ) : ℝ) ((352522519 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3294183 22 (1814988429 / 1000000) (181498843 / 100000) (187595859 / 12500000)
      (1500766877 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3294183 (-436) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1500 289 598 (175953477 / 50000) (352522519 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1500, right1500]
  decide +kernel

private theorem left1501 :
    midRow31.midSum true 1210 291 = 159588193739897878641048001554443228944272282300 := by
  exact ShortRow.mid_forward left1500 (k := 1500) (by decide) (by decide +kernel)

private theorem right1501 :
    midRow31.midSum false 1502 597 = -19054467574894714930666810703879649868519835036 := by
  exact ShortRow.mid_backward (k := 1501) (i := 597) right1500 (by decide +kernel)

private theorem cell3305815 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((352522519 / 100000 : ℚ) : ℝ) ((353118689 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3305815 22 (909095017 / 500000) (363638007 / 200000) (1501119357 / 100000000)
      (750559681 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3305815 (-270) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1501 290 597 (352522519 / 100000) (353118689 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1501, right1501]
  decide +kernel

private theorem cell3317100 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((353118689 / 100000 : ℚ) : ℝ) ((176861363 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3317100 22 (1821290751 / 1000000) (28457668 / 15625) (93841259 / 6250000)
      (1501460149 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3317100 (-407) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1501 290 597 (353118689 / 100000) (176861363 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1501, right1501]
  decide +kernel

private theorem cell3328553 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((176861363 / 50000 : ℚ) : ℝ) ((11072409 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 3328553 22 (22805403 / 12500) (1824432241 / 1000000) (1501804821 / 100000000)
      (750902413 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3328553 (-380) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1501 290 597 (176861363 / 50000) (11072409 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1501, right1501]
  decide +kernel

private theorem left1502 :
    midRow31.midSum true 1210 292 = 160235508970700827601667481586350429209049368816 := by
  exact ShortRow.mid_forward left1501 (k := 1501) (by decide) (by decide +kernel)

private theorem right1502 :
    midRow31.midSum false 1503 596 = -18838682661536446230138755961324306582167012584 := by
  exact ShortRow.mid_backward (k := 1502) (i := 596) right1501 (by decide +kernel)

private theorem cell3339842 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11072409 / 3125 : ℚ) : ℝ) ((177444099 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3339842 22 (91376173 / 50000) (1827523461 / 1000000) (1502143403 / 100000000)
      (93883963 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3339842 (-227) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1502 291 596 (11072409 / 3125) (177444099 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1502, right1502]
  decide +kernel

private theorem cell3350708 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((177444099 / 50000 : ℚ) : ℝ) ((355457527 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3350708 22 (915246961 / 500000) (1830493923 / 1000000) (75123411 / 5000000)
      (60098729 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3350708 (-314) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1502 291 596 (177444099 / 50000) (355457527 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1502, right1502]
  decide +kernel

private theorem cell3361557 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((355457527 / 100000 : ℚ) : ℝ) ((44498577 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 3361557 22 (366690987 / 200000) (229181867 / 125000) (1502791479 / 100000000)
      (375697871 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3361557 (-31) :=
    (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1502 291 596 (355457527 / 100000) (44498577 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1502, right1502]
  decide +kernel

private theorem left1503 :
    midRow31.midSum true 1210 293 = 160880284785936067945959239219172786301871298348 := by
  exact ShortRow.mid_forward left1502 (k := 1502) (by decide) (by decide +kernel)

private theorem right1503 :
    midRow31.midSum false 1504 595 = -18623744245707361494944655348648612569408442576 := by
  exact ShortRow.mid_backward (k := 1503) (i := 595) right1502 (by decide +kernel)

private theorem cell3371694 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44498577 / 12500 : ℚ) : ℝ) ((71304803 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3371694 22 (1836217307 / 1000000) (459054327 / 250000) (751546291 / 50000000)
      (1503092587 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3371694 (-207) := (fixedShort_ticks_29 psiTick_after_28).2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1503 292 595 (44498577 / 12500) (71304803 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1503, right1503]
  decide +kernel

private theorem cell3381928 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((71304803 / 20000 : ℚ) : ℝ) ((71407933 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3381928 22 (1839001903 / 1000000) (114937619 / 62500) (1503395649 / 100000000)
      (751697827 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3381928 (-143) := (fixedShort_ticks_29 psiTick_after_28).2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1503 292 595 (71304803 / 20000) (71407933 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1503, right1503]
  decide +kernel

private theorem cell3391799 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((71407933 / 20000 : ℚ) : ℝ) ((71509583 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3391799 22 (92084187 / 50000) (1841683741 / 1000000) (1503687099 / 100000000)
      (23495111 / 1562500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3391799 (-220) := (fixedShort_ticks_29 psiTick_after_28).2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1503 292 595 (71407933 / 20000) (71509583 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1503, right1503]
  decide +kernel

private theorem cell3401543 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((71509583 / 20000 : ℚ) : ℝ) ((8950899 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 3401543 22 (115270453 / 62500) (1844327249 / 1000000) (1503973969 / 100000000)
      (751986987 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3401543 (-171) := (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1503 292 595 (71509583 / 20000) (8950899 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1503, right1503]
  decide +kernel

private theorem left1504 :
    midRow31.midSum true 1210 294 = 161522479462942501380470187743484632000420903172 := by
  exact ShortRow.mid_forward left1503 (k := 1503) (by decide) (by decide +kernel)

private theorem right1504 :
    midRow31.midSum false 1505 594 = -18409666053623379964699169303196560305580563044 := by
  exact ShortRow.mid_backward (k := 1504) (i := 594) right1503 (by decide +kernel)

private theorem cell3410912 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8950899 / 2500 : ℚ) : ℝ) ((35852147 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3410912 22 (461716363 / 250000) (1846865453 / 1000000) (23503891 / 1562500)
      (1504249029 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3410912 (-319) := (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1504 293 594 (8950899 / 2500) (35852147 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1504, right1504]
  decide +kernel

private theorem cell3420246 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((35852147 / 10000 : ℚ) : ℝ) ((11218456 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 3420246 22 (184939071 / 100000) (1849390711 / 1000000) (1504522301 / 100000000)
      (752261153 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3420246 (-329) := (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1504 293 594 (35852147 / 10000) (11218456 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1504, right1504]
  decide +kernel

/-- The fixed cuts on row 31 cover the closed interval from
3500.69171 to 3589.90592. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3259578 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3500.69171 3589.90592 := by
  have h := cell3259578 hrh
  have h := h.join (cell3270962 hrh)
  have h := h.join (cell3282615 hrh)
  have h := h.join (cell3294183 hrh)
  have h := h.join (cell3305815 hrh)
  have h := h.join (cell3317100 hrh)
  have h := h.join (cell3328553 hrh)
  have h := h.join (cell3339842 hrh)
  have h := h.join (cell3350708 hrh)
  have h := h.join (cell3361557 hrh)
  have h := h.join (cell3371694 hrh)
  have h := h.join (cell3381928 hrh)
  have h := h.join (cell3391799 hrh)
  have h := h.join (cell3401543 hrh)
  have h := h.join (cell3410912 hrh)
  have h := h.join (cell3420246 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
