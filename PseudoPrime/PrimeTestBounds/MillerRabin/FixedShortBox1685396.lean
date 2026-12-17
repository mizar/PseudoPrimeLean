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

/-! # Fixed cuts from 1685396 to 1704615 on row 24 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1433 :
    midRow24.midSum true 1210 223 = 97113307359036553106601220504324366128835919356 := by
  decide +kernel

private theorem right1433 :
    midRow24.midSum false 1434 665 = -13211306692539255123601902599094573667596887596 := by
  decide +kernel

private theorem cell1685396 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((252523 / 100 : ℚ) : ℝ) ((252821683 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1685396 21 (1298228023 / 1000000) (162278503 / 125000) (358437777 / 25000000)
      (1433751113 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1685396 (163) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1433 222 665 (252523 / 100) (252821683 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1433, right1433]
  decide +kernel

private theorem cell1689430 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((252821683 / 100000 : ℚ) : ℝ) ((253112839 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1689430 21 (5199123 / 4000) (1299780751 / 1000000) (1433990173 / 100000000)
      (716995089 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1689430 (144) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1433 222 665 (252821683 / 100000) (253112839 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1433, right1433]
  decide +kernel

private theorem left1434 :
    midRow24.midSum true 1210 224 = 97565994035676998852130888501855116045373418136 := by
  exact ShortRow.mid_forward left1433 (k := 1433) (by decide) (by decide +kernel)

private theorem right1434 :
    midRow24.midSum false 1435 664 = -13060397852199724100125731912640420711356214440 := by
  exact ShortRow.mid_backward (k := 1434) (i := 664) right1433 (by decide +kernel)

private theorem cell1693366 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((253112839 / 100000 : ℚ) : ℝ) ((126698187 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1693366 21 (1301293971 / 1000000) (325323493 / 250000) (8963893 / 625000)
      (286844577 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1693366 (121) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1434 223 664 (253112839 / 100000) (126698187 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1434, right1434]
  decide +kernel

private theorem cell1697204 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((126698187 / 50000 : ℚ) : ℝ) ((253665181 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1697204 21 (651383911 / 500000) (1302767823 / 1000000) (179306159 / 12500000)
      (1434449277 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1697204 (172) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1434 223 664 (126698187 / 50000) (253665181 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1434, right1434]
  decide +kernel

private theorem cell1700847 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((253665181 / 100000 : ℚ) : ℝ) ((253942993 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1700847 21 (5216661 / 4000) (1304165251 / 1000000) (143466369 / 10000000)
      (286932739 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1700847 (-33) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1434 223 664 (253665181 / 100000) (253942993 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1434, right1434]
  decide +kernel

private theorem cell1704615 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((253942993 / 100000 : ℚ) : ℝ) ((127103087 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1704615 21 (1305609053 / 1000000) (652804527 / 500000) (1434884981 / 100000000)
      (717442493 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1704615 (7) :=
    (fixedShort_ticks_13 psiTick_after_12).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1434 223 664 (253942993 / 100000) (127103087 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1434, right1434]
  decide +kernel

/-- The fixed cuts on row 24 cover the closed interval from
2525.23 to 2542.06174. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1685396 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2525.23 2542.06174 := by
  have h := cell1685396 hrh
  have h := h.join (cell1689430 hrh)
  have h := h.join (cell1693366 hrh)
  have h := h.join (cell1697204 hrh)
  have h := h.join (cell1700847 hrh)
  have h := h.join (cell1704615 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
