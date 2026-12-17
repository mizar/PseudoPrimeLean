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

/-! # Fixed cuts from 2185496 to 2287682 on row 27 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1459 :
    midRow27.midSum true 1210 249 = 119803640107740200305966249356041530156187658548 := by
  decide +kernel

private theorem right1459 :
    midRow27.midSum false 1460 639 = -15991271779264863605210941706491023084370013236 := by
  decide +kernel

private theorem cell2185496 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((287169373 / 100000 : ℚ) : ℝ) ((287643379 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2185496 21 (739171157 / 500000) (295668463 / 200000) (729867667 / 50000000)
      (1459735339 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2185496 (-221) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1459 248 639 (287169373 / 100000) (287643379 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1459, right1459]
  decide +kernel

private theorem left1460 :
    midRow27.midSum true 1210 250 = 120337535339438380692572911561132132768507628484 := by
  exact ShortRow.mid_forward left1459 (k := 1459) (by decide) (by decide +kernel)

private theorem right1460 :
    midRow27.midSum false 1461 638 = -15813291825626163140712328083357876279811823840 := by
  exact ShortRow.mid_backward (k := 1460) (i := 638) right1459 (by decide +kernel)

private theorem cell2192789 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((287643379 / 100000 : ℚ) : ℝ) ((288120037 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2192789 21 (740403437 / 500000) (2369291 / 1600) (730034239 / 50000000)
      (1460068483 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2192789 (-235) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1460 249 638 (287643379 / 100000) (288120037 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1460, right1460]
  decide +kernel

private theorem cell2200135 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((288120037 / 100000 : ℚ) : ℝ) ((72143933 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2200135 21 (296657041 / 200000) (741642603 / 500000) (730201463 / 50000000)
      (1460402931 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2200135 (-17) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1460 249 638 (288120037 / 100000) (72143933 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1460, right1460]
  decide +kernel

private theorem cell2207169 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((72143933 / 25000 : ℚ) : ℝ) ((289038947 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2207169 21 (1485654401 / 1000000) (742827201 / 500000) (1460722123 / 100000000)
      (91295133 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2207169 (-109) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1460 249 638 (72143933 / 25000) (289038947 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1460, right1460]
  decide +kernel

private theorem left1461 :
    midRow27.midSum true 1210 251 = 120869434409764420157640429746651393085134801584 := by
  exact ShortRow.mid_forward left1460 (k := 1460) (by decide) (by decide +kernel)

private theorem right1461 :
    midRow27.midSum false 1462 637 = -15635978965046369937286029809495989622027895676 := by
  exact ShortRow.mid_backward (k := 1461) (i := 637) right1460 (by decide +kernel)

private theorem cell2214331 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((289038947 / 100000 : ℚ) : ℝ) ((28949791 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2214331 21 (744031417 / 500000) (297612567 / 200000) (730523043 / 50000000)
      (1461046091 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2214331 (-92) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1461 250 637 (289038947 / 100000) (28949791 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1461, right1461]
  decide +kernel

private theorem cell2221439 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28949791 / 10000 : ℚ) : ℝ) ((289936269 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2221439 21 (1490449261 / 1000000) (745224631 / 500000) (365341643 / 25000000)
      (1461366577 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2221439 (84) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1461 250 637 (28949791 / 10000) (289936269 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1461, right1461]
  decide +kernel

private theorem cell2228238 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((289936269 / 100000 : ℚ) : ℝ) ((290385443 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2228238 21 (746364187 / 500000) (11941827 / 8000) (1461672167 / 100000000)
      (365418043 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2228238 (-81) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1461 250 637 (289936269 / 100000) (290385443 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1461, right1461]
  decide +kernel

private theorem cell2235216 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((290385443 / 100000 : ℚ) : ℝ) ((290825771 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2235216 21 (747531939 / 500000) (1495063879 / 1000000) (36549621 / 2500000)
      (292396969 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2235216 (-53) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1461 250 637 (290385443 / 100000) (290825771 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1461, right1461]
  decide +kernel

private theorem left1462 :
    midRow27.midSum true 1210 252 = 121399298800292681786504896621266227194415437720 := by
  exact ShortRow.mid_forward left1461 (k := 1461) (by decide) (by decide +kernel)

private theorem right1462 :
    midRow27.midSum false 1463 636 = -15459344356678432885685675559137810722648207000 := by
  exact ShortRow.mid_backward (k := 1462) (i := 636) right1461 (by decide +kernel)

private theorem cell2242067 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((290825771 / 100000 : ℚ) : ℝ) ((72814089 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2242067 21 (1497353331 / 1000000) (374338333 / 250000) (731145437 / 50000000)
      (1462290879 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2242067 (-27) := (fixedShort_ticks_20 psiTick_after_19).2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1462 251 636 (290825771 / 100000) (72814089 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1462, right1462]
  decide +kernel

private theorem cell2248776 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((72814089 / 25000 : ℚ) : ℝ) ((14584259 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2248776 21 (187448993 / 125000) (299918389 / 200000) (73129483 / 5000000)
      (292517933 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2248776 (-96) := (fixedShort_ticks_20 psiTick_after_19).2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1462 251 636 (72814089 / 25000) (14584259 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1462, right1462]
  decide +kernel

private theorem cell2255468 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14584259 / 5000 : ℚ) : ℝ) ((292092371 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2255468 21 (37545539 / 25000) (1501821561 / 1000000) (731443401 / 50000000)
      (1462886807 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2255468 (35) := (fixedShort_ticks_20 psiTick_after_19).2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1462 251 636 (14584259 / 5000) (292092371 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1462, right1462]
  decide +kernel

private theorem left1463 :
    midRow27.midSum true 1210 253 = 121927094748233310964549924221899544036963865904 := by
  exact ShortRow.mid_forward left1462 (k := 1462) (by decide) (by decide +kernel)

private theorem right1463 :
    midRow27.midSum false 1464 635 = -15283399254785636836058447676056130649481387816 := by
  exact ShortRow.mid_backward (k := 1463) (i := 635) right1462 (by decide +kernel)

private theorem cell2261832 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((292092371 / 100000 : ℚ) : ℝ) ((29250883 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2261832 21 (375984707 / 250000) (1503938829 / 1000000) (365792141 / 25000000)
      (1463168569 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2261832 (-169) := (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1463 252 635 (292092371 / 100000) (29250883 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1463, right1463]
  decide +kernel

private theorem cell2268350 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((29250883 / 10000 : ℚ) : ℝ) ((292921911 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2268350 21 (753052123 / 500000) (1506104247 / 1000000) (1463456323 / 100000000)
      (182932041 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2268350 (-252) := (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1463 252 635 (29250883 / 10000) (292921911 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1463, right1463]
  decide +kernel

private theorem cell2274824 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((292921911 / 100000 : ℚ) : ℝ) ((146672159 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2274824 21 (23566437 / 15625) (1508251969 / 1000000) (731870661 / 50000000)
      (1463741327 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2274824 (-482) := (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1463 252 635 (292921911 / 100000) (146672159 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1463, right1463]
  decide +kernel

private theorem left1464 :
    midRow27.midSum true 1210 254 = 122452788203446112083551178940787136694048341928 := by
  exact ShortRow.mid_forward left1463 (k := 1463) (by decide) (by decide +kernel)

private theorem right1464 :
    midRow27.midSum false 1465 634 = -15108154809773847513600406247460330657808682164 := by
  exact ShortRow.mid_backward (k := 1464) (i := 634) right1463 (by decide +kernel)

private theorem cell2281454 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((146672159 / 50000 : ℚ) : ℝ) ((293740563 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2281454 21 (1510448277 / 1000000) (755224139 / 500000) (1464032349 / 100000000)
      (732016177 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2281454 (-346) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1464 253 634 (146672159 / 50000) (293740563 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1464, right1464]
  decide +kernel

private theorem cell2287682 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((293740563 / 100000 : ℚ) : ℝ) ((7352723 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2287682 21 (47265891 / 31250) (1512508513 / 1000000) (1464304961 / 100000000)
      (732152483 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2287682 (-192) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1464 253 634 (293740563 / 100000) (7352723 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1464, right1464]
  decide +kernel

/-- The fixed cuts on row 27 cover the closed interval from
2871.69373 to 2941.0892. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2185496 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2871.69373 2941.0892 := by
  have h := cell2185496 hrh
  have h := h.join (cell2192789 hrh)
  have h := h.join (cell2200135 hrh)
  have h := h.join (cell2207169 hrh)
  have h := h.join (cell2214331 hrh)
  have h := h.join (cell2221439 hrh)
  have h := h.join (cell2228238 hrh)
  have h := h.join (cell2235216 hrh)
  have h := h.join (cell2242067 hrh)
  have h := h.join (cell2248776 hrh)
  have h := h.join (cell2255468 hrh)
  have h := h.join (cell2261832 hrh)
  have h := h.join (cell2268350 hrh)
  have h := h.join (cell2274824 hrh)
  have h := h.join (cell2281454 hrh)
  have h := h.join (cell2287682 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
