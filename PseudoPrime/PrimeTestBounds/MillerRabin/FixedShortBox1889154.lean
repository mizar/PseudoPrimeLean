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

/-! # Fixed cuts from 1889154 to 1969821 on row 26 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1445 :
    midRow26.midSum true 1210 235 = 109205266142789713994641124482907453443449372800 := by
  decide +kernel

private theorem right1445 :
    midRow26.midSum false 1446 653 = -15926043505461424428163266415849252522061981336 := by
  decide +kernel

private theorem cell1889154 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((267188761 / 100000 : ℚ) : ℝ) ((26747207 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1889154 21 (687232493 / 500000) (1374464987 / 1000000) (361290991 / 25000000)
      (1445163969 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1889154 (-54) := (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1445 234 653 (267188761 / 100000) (26747207 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1445, right1445]
  decide +kernel

private theorem cell1893205 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26747207 / 10000 : ℚ) : ℝ) ((133889977 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1893205 21 (1375937861 / 1000000) (687968931 / 500000) (1445378169 / 100000000)
      (722689087 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1893205 (-177) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1445 234 653 (26747207 / 10000) (133889977 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1445, right1445]
  decide +kernel

private theorem cell1897612 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((133889977 / 50000 : ℚ) : ℝ) ((2680953 / 1000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1897612 21 (86096149 / 62500) (275507677 / 200000) (1445610679 / 100000000)
      (361402671 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1897612 (-125) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1445 234 653 (133889977 / 50000) (2680953 / 1000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1445, right1445]
  decide +kernel

private theorem cell1902131 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2680953 / 1000 : ℚ) : ℝ) ((53682179 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1902131 21 (1379177653 / 1000000) (689588827 / 500000) (1445848537 / 100000000)
      (722924271 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1902131 (-4) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1445 234 653 (2680953 / 1000) (53682179 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1445, right1445]
  decide +kernel

private theorem left1446 :
    midRow26.midSum true 1210 236 = 109720504631966012640224888119112384242409991352 := by
  exact ShortRow.mid_forward left1445 (k := 1445) (by decide) (by decide +kernel)

private theorem right1446 :
    midRow26.midSum false 1447 652 = -15754284087748285844774172425107026791376425984 := by
  exact ShortRow.mid_backward (k := 1446) (i := 652) right1445 (by decide +kernel)

private theorem cell1906659 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((53682179 / 20000 : ℚ) : ℝ) ((26873181 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1906659 21 (276163647 / 200000) (345204559 / 250000) (1446086303 / 100000000)
      (361521577 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1906659 (60) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1446 235 652 (53682179 / 20000) (26873181 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1446, right1446]
  decide +kernel

private theorem cell1911269 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26873181 / 10000 : ℚ) : ℝ) ((134541199 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1911269 21 (1382486527 / 1000000) (21601352 / 15625) (289265559 / 20000000)
      (7231639 / 500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1911269 (-125) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1446 235 652 (26873181 / 10000) (134541199 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1446, right1446]
  decide +kernel

private theorem cell1916312 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((134541199 / 50000 : ℚ) : ℝ) ((8420346 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1916312 21 (692154607 / 500000) (276861843 / 200000) (180823913 / 12500000)
      (1446591309 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1916312 (-191) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1446 235 652 (134541199 / 50000) (8420346 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1446, right1446]
  decide +kernel

private theorem cell1921622 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8420346 / 3125 : ℚ) : ℝ) ((269822661 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1921622 21 (1386225811 / 1000000) (346556453 / 250000) (289373603 / 20000000)
      (72343401 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1921622 (-107) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1446 235 652 (8420346 / 3125) (269822661 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1446, right1446]
  decide +kernel

private theorem left1447 :
    midRow26.midSum true 1210 237 = 110233983454116199090905684619138286480240136740 := by
  exact ShortRow.mid_forward left1446 (k := 1446) (by decide) (by decide +kernel)

private theorem right1447 :
    midRow26.midSum false 1448 651 = -15583111251212427010651919589445885609469715184 := by
  exact ShortRow.mid_backward (k := 1447) (i := 651) right1446 (by decide +kernel)

private theorem cell1926981 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((269822661 / 100000 : ℚ) : ℝ) ((135106271 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1926981 21 (1388157411 / 1000000) (347039353 / 250000) (723573253 / 50000000)
      (1447146511 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1926981 (-187) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1447 236 651 (269822661 / 100000) (135106271 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1447, right1447]
  decide +kernel

private theorem cell1932613 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((135106271 / 50000 : ℚ) : ℝ) ((33827813 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1932613 21 (34754613 / 25000) (1390184521 / 1000000) (1447438351 / 100000000)
      (361859589 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1932613 (-289) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1447 236 651 (135106271 / 50000) (33827813 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1447, right1447]
  decide +kernel

private theorem cell1938543 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((33827813 / 12500 : ℚ) : ℝ) ((271024857 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1938543 21 (87019731 / 62500) (1392315697 / 1000000) (1447744719 / 100000000)
      (361936181 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1938543 (-116) :=
    (fixedShort_ticks_16 psiTick_after_15).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1447 236 651 (33827813 / 12500) (271024857 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1447, right1447]
  decide +kernel

private theorem left1448 :
    midRow26.midSum true 1210 238 = 110745672022066600213373036068855419646602792160 := by
  exact ShortRow.mid_forward left1447 (k := 1447) (by decide) (by decide +kernel)

private theorem right1448 :
    midRow26.midSum false 1449 650 = -15412535191578405617667729933510083418360770748 := by
  exact ShortRow.mid_backward (k := 1448) (i := 650) right1447 (by decide +kernel)

private theorem cell1944372 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((271024857 / 100000 : ℚ) : ℝ) ((271451089 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1944372 21 (1394407401 / 1000000) (697203701 / 500000) (724022479 / 50000000)
      (1448044963 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1944372 (-276) := (fixedShort_ticks_17 psiTick_after_16).2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1448 237 650 (271024857 / 100000) (271451089 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1448, right1448]
  decide +kernel

private theorem cell1950556 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((271451089 / 100000 : ℚ) : ℝ) ((271885693 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1950556 21 (139662307 / 100000) (1396623071 / 1000000) (1448362499 / 100000000)
      (181045313 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1950556 (-285) := (fixedShort_ticks_17 psiTick_after_16).2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1448 237 650 (271451089 / 100000) (271885693 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1448, right1448]
  decide +kernel

private theorem cell1956873 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((271885693 / 100000 : ℚ) : ℝ) ((272326829 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1956873 21 (87430173 / 62500) (1398882769 / 1000000) (181085729 / 12500000)
      (1448685837 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1956873 (-285) := (fixedShort_ticks_17 psiTick_after_16).2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1448 237 650 (271885693 / 100000) (272326829 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1448, right1448]
  decide +kernel

private theorem left1449 :
    midRow26.midSum true 1210 239 = 111255539486219099693486735118905216348170726928 := by
  exact ShortRow.mid_forward left1448 (k := 1448) (by decide) (by decide +kernel)

private theorem right1449 :
    midRow26.midSum false 1450 649 = -15242564516851303424180007446169053780253135060 := by
  exact ShortRow.mid_backward (k := 1449) (i := 649) right1448 (by decide +kernel)

private theorem cell1963294 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((272326829 / 100000 : ℚ) : ℝ) ((68193623 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1963294 21 (700587967 / 500000) (280235187 / 200000) (1449013421 / 100000000)
      (724506713 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1963294 (-298) := (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1449 238 649 (272326829 / 100000) (68193623 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1449, right1449]
  decide +kernel

private theorem cell1969821 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((68193623 / 25000 : ℚ) : ℝ) ((13660043 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1969821 21 (1403503117 / 1000000) (701751559 / 500000) (1449345321 / 100000000)
      (724672663 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1969821 (-36) := (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1449 238 649 (68193623 / 25000) (13660043 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1449, right1449]
  decide +kernel

/-- The fixed cuts on row 26 cover the closed interval from
2671.88761 to 2732.0086. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1889154 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2671.88761 2732.0086 := by
  have h := cell1889154 hrh
  have h := h.join (cell1893205 hrh)
  have h := h.join (cell1897612 hrh)
  have h := h.join (cell1902131 hrh)
  have h := h.join (cell1906659 hrh)
  have h := h.join (cell1911269 hrh)
  have h := h.join (cell1916312 hrh)
  have h := h.join (cell1921622 hrh)
  have h := h.join (cell1926981 hrh)
  have h := h.join (cell1932613 hrh)
  have h := h.join (cell1938543 hrh)
  have h := h.join (cell1944372 hrh)
  have h := h.join (cell1950556 hrh)
  have h := h.join (cell1956873 hrh)
  have h := h.join (cell1963294 hrh)
  have h := h.join (cell1969821 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
