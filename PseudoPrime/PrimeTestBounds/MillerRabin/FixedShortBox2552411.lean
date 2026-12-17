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

/-! # Fixed cuts from 2552411 to 2656726 on row 29 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1475 :
    midRow29.midSum true 1210 265 = 135776128918227491694745606803081901867320035996 := by
  decide +kernel

private theorem right1475 :
    midRow29.midSum false 1476 623 = -18443315192144165375915320031337028162815530084 := by
  decide +kernel

private theorem cell2552411 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((310110353 / 100000 : ℚ) : ℝ) ((15520883 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2552411 21 (1597626677 / 1000000) (798813339 / 500000) (737627447 / 50000000)
      (1475254899 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2552411 (357) := (fixedShort_ticks_23 psiTick_after_22).2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1475 264 623 (310110353 / 100000) (15520883 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1475, right1475]
  decide +kernel

private theorem cell2557519 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15520883 / 5000 : ℚ) : ℝ) ((77685169 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2557519 21 (1599224499 / 1000000) (3198449 / 2000) (737727409 / 50000000)
      (1475454823 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2557519 (331) := (fixedShort_ticks_23 psiTick_after_22).2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1475 264 623 (15520883 / 5000) (77685169 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1475, right1475]
  decide +kernel

private theorem cell2562894 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((77685169 / 25000 : ℚ) : ℝ) ((311082211 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2562894 21 (1600904119 / 1000000) (40022603 / 25000) (737832381 / 50000000)
      (1475664767 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2562894 (278) := (fixedShort_ticks_23 psiTick_after_22).2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1475 264 623 (77685169 / 25000) (311082211 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1475, right1475]
  decide +kernel

private theorem cell2568584 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((311082211 / 100000 : ℚ) : ℝ) ((31144081 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2568584 21 (320536051 / 200000) (25041879 / 15625) (1475886531 / 100000000)
      (184485817 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2568584 (241) := (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1475 264 623 (311082211 / 100000) (31144081 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1475, right1475]
  decide +kernel

private theorem left1476 :
    midRow29.midSum true 1210 266 = 136374625954924848934903043808553865206386084340 := by
  exact ShortRow.mid_forward left1475 (k := 1475) (by decide) (by decide +kernel)

private theorem right1476 :
    midRow29.midSum false 1477 622 = -18243802902651363888808928124352047817249486644 := by
  exact ShortRow.mid_backward (k := 1476) (i := 622) right1475 (by decide +kernel)

private theorem cell2574564 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((31144081 / 10000 : ℚ) : ℝ) ((6236239 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2574564 21 (320908959 / 200000) (401136199 / 250000) (1476119073 / 100000000)
      (738059539 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2574564 (248) := (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1476 265 622 (31144081 / 10000) (6236239 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1476, right1476]
  decide +kernel

private theorem cell2580761 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6236239 / 2000 : ℚ) : ℝ) ((156106343 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2580761 21 (1606474711 / 1000000) (200809339 / 125000) (295271897 / 20000000)
      (147635949 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2580761 (81) := (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1476 265 622 (6236239 / 2000) (156106343 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1476, right1476]
  decide +kernel

private theorem cell2587461 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((156106343 / 50000 : ℚ) : ℝ) ((19539719 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2587461 21 (1608558671 / 1000000) (100534917 / 62500) (738309381 / 50000000)
      (1476618767 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2587461 (-9) := (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1476 265 622 (156106343 / 50000) (19539719 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1476, right1476]
  decide +kernel

private theorem cell2594539 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19539719 / 6250 : ℚ) : ℝ) ((6261263 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2594539 21 (64430291 / 40000) (402689319 / 250000) (738445969 / 50000000)
      (1476891943 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2594539 (72) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1476 265 622 (19539719 / 6250) (6261263 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1476, right1476]
  decide +kernel

private theorem left1477 :
    midRow29.midSum true 1210 267 = 136971066415657578950030788152525849032739154080 := by
  exact ShortRow.mid_forward left1476 (k := 1476) (by decide) (by decide +kernel)

private theorem right1477 :
    midRow29.midSum false 1478 621 = -18044976164040078347373914593120757736807418648 := by
  exact ShortRow.mid_backward (k := 1477) (i := 621) right1476 (by decide +kernel)

private theorem cell2601708 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6261263 / 2000 : ℚ) : ℝ) ((313504263 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2601708 21 (1612981091 / 1000000) (403245273 / 250000) (1477167869 / 100000000)
      (738583937 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2601708 (57) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1477 266 621 (6261263 / 2000) (313504263 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1477, right1477]
  decide +kernel

private theorem cell2609113 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((313504263 / 100000 : ℚ) : ℝ) ((19621517 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2609113 21 (1615274899 / 1000000) (16152749 / 10000) (295490417 / 20000000)
      (147745209 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2609113 (183) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1477 266 621 (313504263 / 100000) (19621517 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1477, right1477]
  decide +kernel

private theorem cell2616510 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19621517 / 6250 : ℚ) : ℝ) ((12576193 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2616510 21 (1617562981 / 1000000) (808781491 / 500000) (147773519 / 10000000)
      (295547039 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2616510 (78) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1477 266 621 (19621517 / 6250) (12576193 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1477, right1477]
  decide +kernel

private theorem left1478 :
    midRow29.midSum true 1210 268 = 137565414644824362103352777003322771658703832692 := by
  exact ShortRow.mid_forward left1477 (k := 1477) (by decide) (by decide +kernel)

private theorem right1478 :
    midRow29.midSum false 1479 620 = -17846846861510748604580877752109731376728514364 := by
  exact ShortRow.mid_backward (k := 1478) (i := 620) right1477 (by decide +kernel)

private theorem cell2624263 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12576193 / 4000 : ℚ) : ℝ) ((314869349 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2624263 21 (323991543 / 200000) (404989429 / 250000) (1478031063 / 100000000)
      (369507767 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2624263 (134) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1478 267 620 (12576193 / 4000) (314869349 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1478, right1478]
  decide +kernel

private theorem cell2632095 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((314869349 / 100000 : ℚ) : ℝ) ((157673687 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2632095 21 (1622373261 / 1000000) (811186631 / 500000) (184791133 / 12500000)
      (1478329069 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2632095 (82) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1478 267 620 (314869349 / 100000) (157673687 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1478, right1478]
  decide +kernel

private theorem cell2640167 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((157673687 / 50000 : ℚ) : ℝ) ((39478223 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2640167 21 (162485907 / 100000) (1624859071 / 1000000) (1478635271 / 100000000)
      (369658819 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2640167 (154) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1478 267 620 (157673687 / 50000) (39478223 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1478, right1478]
  decide +kernel

private theorem cell2648258 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((39478223 / 12500 : ℚ) : ℝ) ((158162863 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2648258 21 (40683673 / 25000) (1627346921 / 1000000) (73947063 / 5000000)
      (295788253 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2648258 (-4) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1478 267 620 (39478223 / 12500) (158162863 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1478, right1478]
  decide +kernel

private theorem left1479 :
    midRow29.midSum true 1210 269 = 138157634681048183658095044554493810925894567944 := by
  exact ShortRow.mid_forward left1478 (k := 1478) (by decide) (by decide +kernel)

private theorem right1479 :
    midRow29.midSum false 1480 619 = -17649425315641459390650500627957994051852324188 := by
  exact ShortRow.mid_backward (k := 1479) (i := 619) right1478 (by decide +kernel)

private theorem cell2656726 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((158162863 / 50000 : ℚ) : ℝ) ((316836289 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2656726 21 (25467916 / 15625) (13039573 / 8000) (1479260507 / 100000000)
      (46226891 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2656726 (-62) :=
    (fixedShort_ticks_23 psiTick_after_22).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_29_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_29_prefix le_rfl)) h
      hz 1479 268 619 (158162863 / 50000) (316836289 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1479, right1479]
  decide +kernel

/-- The fixed cuts on row 29 cover the closed interval from
3101.10353 to 3168.36289. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2552411 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3101.10353 3168.36289 := by
  have h := cell2552411 hrh
  have h := h.join (cell2557519 hrh)
  have h := h.join (cell2562894 hrh)
  have h := h.join (cell2568584 hrh)
  have h := h.join (cell2574564 hrh)
  have h := h.join (cell2580761 hrh)
  have h := h.join (cell2587461 hrh)
  have h := h.join (cell2594539 hrh)
  have h := h.join (cell2601708 hrh)
  have h := h.join (cell2609113 hrh)
  have h := h.join (cell2616510 hrh)
  have h := h.join (cell2624263 hrh)
  have h := h.join (cell2632095 hrh)
  have h := h.join (cell2640167 hrh)
  have h := h.join (cell2648258 hrh)
  have h := h.join (cell2656726 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
