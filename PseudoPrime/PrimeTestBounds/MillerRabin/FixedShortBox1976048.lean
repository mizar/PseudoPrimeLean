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

/-! # Fixed cuts from 1976048 to 2067573 on row 26 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1449 :
    midRow26.midSum true 1210 239 = 111255539486219099693486735118905216348170726928 := by
  decide +kernel

private theorem right1449 :
    midRow26.midSum false 1450 649 = -15242564516851303424180007446169053780253135060 := by
  decide +kernel

private theorem cell1976048 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13660043 / 5000 : ℚ) : ℝ) ((68400863 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1976048 21 (21964371 / 15625) (281143949 / 200000) (724830471 / 50000000)
      (1449660947 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1976048 (239) := (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1449 238 649 (13660043 / 5000) (68400863 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1449, right1449]
  decide +kernel

private theorem cell1981937 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((68400863 / 25000 : ℚ) : ℝ) ((274019477 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1981937 21 (703906421 / 500000) (1407812843 / 1000000) (724979259 / 50000000)
      (1449958523 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1981937 (117) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1449 238 649 (68400863 / 25000) (274019477 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1449, right1449]
  decide +kernel

private theorem left1450 :
    midRow26.midSum true 1210 240 = 111763542411768091938250416501870031051507828584 := by
  exact ShortRow.mid_forward left1449 (k := 1449) (by decide) (by decide +kernel)

private theorem right1450 :
    midRow26.midSum false 1451 648 = -15073215346990059030959171315984986786822574840 := by
  exact ShortRow.mid_backward (k := 1450) (i := 648) right1449 (by decide +kernel)

private theorem cell1988031 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((274019477 / 100000 : ℚ) : ℝ) ((274439277 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1988031 21 (1409975531 / 1000000) (352493883 / 250000) (1450265523 / 100000000)
      (181283191 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1988031 (83) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1450 239 648 (274019477 / 100000) (274439277 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1450, right1450]
  decide +kernel

private theorem cell1994191 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((274439277 / 100000 : ℚ) : ℝ) ((137429917 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1994191 21 (1412158277 / 1000000) (706079139 / 500000) (1450574899 / 100000000)
      (181321863 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1994191 (70) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1450 239 648 (274439277 / 100000) (137429917 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1450, right1450]
  decide +kernel

private theorem cell2000370 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((137429917 / 50000 : ℚ) : ℝ) ((275294437 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2000370 21 (1414344371 / 1000000) (353586093 / 250000) (145088427 / 10000000)
      (58035371 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2000370 (-95) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1450 239 648 (137429917 / 50000) (275294437 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1450, right1450]
  decide +kernel

private theorem left1451 :
    midRow26.midSum true 1210 241 = 112269652178309926582540378456660140858924826316 := by
  exact ShortRow.mid_forward left1450 (k := 1450) (by decide) (by decide +kernel)

private theorem right1451 :
    midRow26.midSum false 1452 647 = -14904498930911159481231108830189308687867460268 := by
  exact ShortRow.mid_backward (k := 1451) (i := 647) right1450 (by decide +kernel)

private theorem cell2006767 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((275294437 / 100000 : ℚ) : ℝ) ((6893131 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2006767 21 (1416604037 / 1000000) (708302019 / 500000) (29024071 / 2000000)
      (290240711 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2006767 (-86) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1451 240 647 (275294437 / 100000) (6893131 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1451, right1451]
  decide +kernel

private theorem cell2013117 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6893131 / 2500 : ℚ) : ℝ) ((276157213 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2013117 21 (1418843543 / 1000000) (177355443 / 125000) (36287987 / 2500000)
      (290303897 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2013117 (-142) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1451 240 647 (6893131 / 2500) (276157213 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1451, right1451]
  decide +kernel

private theorem cell2019495 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((276157213 / 100000 : ℚ) : ℝ) ((17287197 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2019495 21 (142108937 / 100000) (1421089371 / 1000000) (1451835801 / 100000000)
      (725917903 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2019495 (-261) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1451 240 647 (276157213 / 100000) (17287197 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1451, right1451]
  decide +kernel

private theorem left1452 :
    midRow26.midSum true 1210 242 = 112773831966114943423770068649271766896179444016 := by
  exact ShortRow.mid_forward left1451 (k := 1451) (by decide) (by decide +kernel)

private theorem right1452 :
    midRow26.midSum false 1453 646 = -14736425866663534496091762166373979662120041396 := by
  exact ShortRow.mid_backward (k := 1452) (i := 646) right1451 (by decide +kernel)

private theorem cell2025971 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17287197 / 6250 : ℚ) : ℝ) ((13851197 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2025971 21 (4448019 / 3125) (1423366081 / 1000000) (726077981 / 50000000)
      (1452155967 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2025971 (-235) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1452 241 646 (17287197 / 6250) (13851197 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1452, right1452]
  decide +kernel

private theorem cell2032322 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13851197 / 5000 : ℚ) : ℝ) ((8670087 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 2032322 21 (712797657 / 500000) (285119063 / 200000) (1452468951 / 100000000)
      (363117239 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2032322 (-211) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1452 241 646 (13851197 / 5000) (8670087 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1452, right1452]
  decide +kernel

private theorem cell2038536 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8670087 / 3125 : ℚ) : ℝ) ((277862367 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2038536 21 (1427773091 / 1000000) (356943273 / 250000) (363193561 / 25000000)
      (1452774249 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2038536 (-310) :=
    (fixedShort_ticks_17 psiTick_after_16).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1452 241 646 (8670087 / 3125) (277862367 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1452, right1452]
  decide +kernel

private theorem left1453 :
    midRow26.midSum true 1210 243 = 113276049709992244214097555918838698955952413816 := by
  exact ShortRow.mid_forward left1452 (k := 1452) (by decide) (by decide +kernel)

private theorem right1453 :
    midRow26.midSum false 1454 645 = -14569006842644150138793102411119247863592487092 := by
  exact ShortRow.mid_backward (k := 1453) (i := 645) right1452 (by decide +kernel)

private theorem cell2044770 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((277862367 / 100000 : ℚ) : ℝ) ((139135801 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2044770 21 (89372159 / 62500) (285990909 / 200000) (290615917 / 20000000)
      (145307959 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2044770 (-304) := (fixedShort_ticks_18 psiTick_after_17).2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1453 242 645 (277862367 / 100000) (139135801 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1453, right1453]
  decide +kernel

private theorem cell2050859 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((139135801 / 50000 : ℚ) : ℝ) ((278660957 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2050859 21 (28641641 / 20000) (1432082051 / 1000000) (726688463 / 50000000)
      (1453376931 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2050859 (-205) := (fixedShort_ticks_18 psiTick_after_17).2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1453 242 645 (139135801 / 50000) (278660957 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1453, right1453]
  decide +kernel

private theorem cell2056661 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((278660957 / 100000 : ℚ) : ℝ) ((139514133 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2056661 21 (1434106341 / 1000000) (717053171 / 500000) (1453659433 / 100000000)
      (726829719 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2056661 (-87) := (fixedShort_ticks_18 psiTick_after_17).2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1453 242 645 (278660957 / 100000) (139514133 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1453, right1453]
  decide +kernel

private theorem cell2062142 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((139514133 / 50000 : ℚ) : ℝ) ((34923971 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2062142 21 (89751001 / 62500) (1436016017 / 1000000) (726962789 / 50000000)
      (1453925583 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2062142 (-167) := (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1453 242 645 (139514133 / 50000) (34923971 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1453, right1453]
  decide +kernel

private theorem left1454 :
    midRow26.midSum true 1210 244 = 113776273071788445602062499544063106159815811776 := by
  exact ShortRow.mid_forward left1453 (k := 1453) (by decide) (by decide +kernel)

private theorem right1454 :
    midRow26.midSum false 1455 644 = -14402252437987297123189262581795133781208155268 := by
  exact ShortRow.mid_backward (k := 1454) (i := 644) right1453 (by decide +kernel)

private theorem cell2067573 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((34923971 / 12500 : ℚ) : ℝ) ((17484393 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2067573 21 (179738221 / 125000) (1437905769 / 1000000) (1454188599 / 100000000)
      (363547151 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2067573 (-243) := (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1454 243 644 (34923971 / 12500) (17484393 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1454, right1454]
  decide +kernel

/-- The fixed cuts on row 26 cover the closed interval from
2732.0086 to 2797.50288. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1976048 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2732.0086 2797.50288 := by
  have h := cell1976048 hrh
  have h := h.join (cell1981937 hrh)
  have h := h.join (cell1988031 hrh)
  have h := h.join (cell1994191 hrh)
  have h := h.join (cell2000370 hrh)
  have h := h.join (cell2006767 hrh)
  have h := h.join (cell2013117 hrh)
  have h := h.join (cell2019495 hrh)
  have h := h.join (cell2025971 hrh)
  have h := h.join (cell2032322 hrh)
  have h := h.join (cell2038536 hrh)
  have h := h.join (cell2044770 hrh)
  have h := h.join (cell2050859 hrh)
  have h := h.join (cell2056661 hrh)
  have h := h.join (cell2062142 hrh)
  have h := h.join (cell2067573 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
