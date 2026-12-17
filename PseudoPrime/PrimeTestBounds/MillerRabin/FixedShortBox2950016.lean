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

/-! # Fixed cuts from 2950016 to 3084322 on row 30 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1489 :
    midRow30.midSum true 1210 279 = 147982741251466845119957102486363406667817434368 := by
  decide +kernel

private theorem right1489 :
    midRow30.midSum false 1490 609 = -18536552381689056933467312775870669454980972764 := by
  decide +kernel

private theorem cell2950016 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((333173617 / 100000 : ℚ) : ℝ) ((333706767 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2950016 22 (1717561061 / 1000000) (858780531 / 500000) (1489732113 / 100000000)
      (744866059 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2950016 (76) := (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1489 278 609 (333173617 / 100000) (333706767 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1489, right1489]
  decide +kernel

private theorem left1490 :
    midRow30.midSum true 1210 280 = 148603018319595624844124106234656922291415237184 := by
  exact ShortRow.mid_forward left1489 (k := 1489) (by decide) (by decide +kernel)

private theorem right1490 :
    midRow30.midSum false 1491 608 = -18329778476776639812932137635462451937895000640 := by
  exact ShortRow.mid_backward (k := 1490) (i := 608) right1489 (by decide +kernel)

private theorem cell2959548 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((333706767 / 100000 : ℚ) : ℝ) ((334220901 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2959548 22 (215041711 / 125000) (1720333689 / 1000000) (1490054709 / 100000000)
      (745027357 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2959548 (291) := (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1490 279 608 (333706767 / 100000) (334220901 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1490, right1490]
  decide +kernel

private theorem cell2968755 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((334220901 / 100000 : ℚ) : ℝ) ((66951763 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2968755 22 (215375943 / 125000) (344601509 / 200000) (1490365321 / 100000000)
      (745182663 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2968755 (47) := (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1490 279 608 (334220901 / 100000) (66951763 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1490, right1490]
  decide +kernel

private theorem cell2978403 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((66951763 / 20000 : ℚ) : ℝ) ((335286231 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2978403 22 (1725805029 / 1000000) (172580503 / 100000) (745344889 / 50000000)
      (1490689783 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2978403 (144) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1490 279 608 (66951763 / 20000) (335286231 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1490, right1490]
  decide +kernel

private theorem left1491 :
    midRow30.midSum true 1210 281 = 149220964790319725320833501297876993161816447284 := by
  exact ShortRow.mid_forward left1490 (k := 1490) (by decide) (by decide +kernel)

private theorem right1491 :
    midRow30.midSum false 1492 607 = -18123783129929738760867530459506578737774917436 := by
  exact ShortRow.mid_backward (k := 1491) (i := 607) right1490 (by decide +kernel)

private theorem cell2987878 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((335286231 / 100000 : ℚ) : ℝ) ((335824561 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2987878 22 (345709589 / 200000) (864273973 / 500000) (1491007397 / 100000000)
      (745503701 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2987878 (2) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1491 280 607 (335286231 / 100000) (335824561 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1491, right1491]
  decide +kernel

private theorem cell2997564 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((335824561 / 100000 : ℚ) : ℝ) ((336350823 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2997564 22 (432836863 / 250000) (1731347453 / 1000000) (1491331049 / 100000000)
      (745665527 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2997564 (84) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1491 280 607 (335824561 / 100000) (336350823 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1491, right1491]
  decide +kernel

private theorem cell3007049 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((336350823 / 100000 : ℚ) : ℝ) ((336879321 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3007049 22 (433521121 / 250000) (346816897 / 200000) (1491646973 / 100000000)
      (745823489 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3007049 (2) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1491 280 607 (336350823 / 100000) (336879321 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1491, right1491]
  decide +kernel

private theorem cell3016588 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((336879321 / 100000 : ℚ) : ℝ) ((337398699 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3016588 22 (1736832749 / 1000000) (6947331 / 4000) (372990923 / 25000000)
      (1491963697 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3016588 (23) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1491 280 607 (336879321 / 100000) (337398699 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1491, right1491]
  decide +kernel

private theorem left1492 :
    midRow30.midSum true 1210 282 = 149836536663675100973955611067293248010989281956 := by
  exact ShortRow.mid_forward left1491 (k := 1491) (by decide) (by decide +kernel)

private theorem right1492 :
    midRow30.midSum false 1493 606 = -17918579341200697652870010168707470653231043544 := by
  exact ShortRow.mid_backward (k := 1492) (i := 606) right1491 (by decide +kernel)

private theorem cell3025978 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((337398699 / 100000 : ℚ) : ℝ) ((168949029 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3025978 22 (347906769 / 200000) (869766923 / 500000) (186534311 / 12500000)
      (1492274493 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3025978 (146) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1492 281 606 (337398699 / 100000) (168949029 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1492, right1492]
  decide +kernel

private theorem cell3035020 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((168949029 / 50000 : ℚ) : ℝ) ((67678219 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3035020 22 (1742130879 / 1000000) (5444159 / 3125) (298514571 / 20000000)
      (74628643 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3035020 (114) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1492 281 606 (168949029 / 50000) (67678219 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1492, right1492]
  decide +kernel

private theorem cell3043961 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((67678219 / 20000 : ℚ) : ℝ) ((6777409 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3043961 22 (872347551 / 500000) (1744695103 / 1000000) (186608377 / 12500000)
      (1492867021 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3043961 (148) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1492 281 606 (67678219 / 20000) (6777409 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1492, right1492]
  decide +kernel

private theorem left1493 :
    midRow30.midSum true 1210 283 = 150449694607210216985351364582689134329723136016 := by
  exact ShortRow.mid_forward left1492 (k := 1492) (by decide) (by decide +kernel)

private theorem right1493 :
    midRow30.midSum false 1494 605 = -17714180221406694732779096245818652186901823548 := by
  exact ShortRow.mid_backward (k := 1493) (i := 605) right1492 (by decide +kernel)

private theorem cell3052666 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6777409 / 2000 : ℚ) : ℝ) ((67864859 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3052666 22 (873594013 / 500000) (1747188027 / 1000000) (186644073 / 12500000)
      (1493152589 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3052666 (298) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1493 282 605 (6777409 / 2000) (67864859 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1493, right1493]
  decide +kernel

private theorem cell3060919 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((67864859 / 20000 : ℚ) : ℝ) ((339763349 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3060919 22 (1749548227 / 1000000) (437387057 / 250000) (1493422573 / 100000000)
      (746711289 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3060919 (329) :=
    (fixedShort_ticks_26 psiTick_after_25).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1493 282 605 (67864859 / 20000) (339763349 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1493, right1493]
  decide +kernel

private theorem cell3068914 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((339763349 / 100000 : ℚ) : ℝ) ((340179367 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3068914 22 (437957903 / 250000) (1751831613 / 1000000) (1493683429 / 100000000)
      (746841717 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3068914 (442) := (fixedShort_ticks_27 psiTick_after_26).2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1493 282 605 (339763349 / 100000) (340179367 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1493, right1493]
  decide +kernel

private theorem cell3076499 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((340179367 / 100000 : ℚ) : ℝ) ((42575983 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 3076499 22 (1753995153 / 1000000) (876997577 / 500000) (37348257 / 2500000)
      (298786057 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3076499 (171) := (fixedShort_ticks_27 psiTick_after_26).2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1493 282 605 (340179367 / 100000) (42575983 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1493, right1493]
  decide +kernel

private theorem left1494 :
    midRow30.midSum true 1210 284 = 151060398953827672502978498790650389391512639696 := by
  exact ShortRow.mid_forward left1493 (k := 1493) (by decide) (by decide +kernel)

private theorem right1494 :
    midRow30.midSum false 1495 604 = -17510598816135383927092011907628149911478120624 := by
  exact ShortRow.mid_backward (k := 1494) (i := 604) right1493 (by decide +kernel)

private theorem cell3084322 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42575983 / 12500 : ℚ) : ℝ) ((341017051 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3084322 22 (1756223789 / 1000000) (175622379 / 100000) (1494184239 / 100000000)
      (373546061 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3084322 (227) := (fixedShort_ticks_27 psiTick_after_26).2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1494 283 604 (42575983 / 12500) (341017051 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1494, right1494]
  decide +kernel

/-- The fixed cuts on row 30 cover the closed interval from
3331.73617 to 3410.17051. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2950016 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3331.73617 3410.17051 := by
  have h := cell2950016 hrh
  have h := h.join (cell2959548 hrh)
  have h := h.join (cell2968755 hrh)
  have h := h.join (cell2978403 hrh)
  have h := h.join (cell2987878 hrh)
  have h := h.join (cell2997564 hrh)
  have h := h.join (cell3007049 hrh)
  have h := h.join (cell3016588 hrh)
  have h := h.join (cell3025978 hrh)
  have h := h.join (cell3035020 hrh)
  have h := h.join (cell3043961 hrh)
  have h := h.join (cell3052666 hrh)
  have h := h.join (cell3060919 hrh)
  have h := h.join (cell3068914 hrh)
  have h := h.join (cell3076499 hrh)
  have h := h.join (cell3084322 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
