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

/-! # Fixed cuts from 2815169 to 2940188 on row 30 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1485 :
    midRow30.midSum true 1210 275 = 145479163843256314157490041203603429264607475220 := by
  decide +kernel

private theorem right1485 :
    midRow30.midSum false 1486 613 = -19371132835884871823896818363654819614211935372 := by
  decide +kernel

private theorem cell2815169 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((162768411 / 50000 : ℚ) : ℝ) ((325903393 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2815169 22 (209730817 / 125000) (1677846537 / 1000000) (1485053283 / 100000000)
      (185631661 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2815169 (-158) := (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1485 274 613 (162768411 / 50000) (325903393 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1485, right1485]
  decide +kernel

private theorem cell2821569 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((325903393 / 100000 : ℚ) : ℝ) ((326293249 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2821569 22 (83987633 / 50000) (1679752661 / 1000000) (297056073 / 20000000)
      (148528037 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2821569 (-229) := (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1485 274 613 (325903393 / 100000) (326293249 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1485, right1485]
  decide +kernel

private theorem cell2828384 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((326293249 / 100000 : ℚ) : ℝ) ((81671901 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2828384 22 (1681780009 / 1000000) (168178001 / 100000) (742760803 / 50000000)
      (1485521611 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2828384 (-110) := (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1485 274 613 (326293249 / 100000) (81671901 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1485, right1485]
  decide +kernel

private theorem cell2835286 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((81671901 / 25000 : ℚ) : ℝ) ((32712103 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2835286 22 (1683830751 / 1000000) (52619711 / 31250) (297153067 / 20000000)
      (74288267 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2835286 (-343) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1485 274 613 (81671901 / 25000) (32712103 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1485, right1485]
  decide +kernel

private theorem left1486 :
    midRow30.midSum true 1210 276 = 146108344564735146812219792227232779627492739984 := by
  exact ShortRow.mid_forward left1485 (k := 1485) (by decide) (by decide +kernel)

private theorem right1486 :
    midRow30.midSum false 1487 612 = -19161392644143670090293228725825701117569101760 := by
  exact ShortRow.mid_backward (k := 1486) (i := 612) right1485 (by decide +kernel)

private theorem cell2842882 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32712103 / 10000 : ℚ) : ℝ) ((20473487 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2842882 22 (1686084813 / 1000000) (843042407 / 500000) (743016443 / 50000000)
      (1486032891 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2842882 (-393) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1486 275 612 (32712103 / 10000) (20473487 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1486, right1486]
  decide +kernel

private theorem cell2850863 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20473487 / 6250 : ℚ) : ℝ) ((328045753 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2850863 22 (42211247 / 25000) (1688449881 / 1000000) (1486313229 / 100000000)
      (743156617 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2850863 (-384) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1486 275 612 (20473487 / 6250) (328045753 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1486, right1486]
  decide +kernel

private theorem cell2859122 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((328045753 / 100000 : ℚ) : ℝ) ((65704009 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2859122 22 (845446923 / 500000) (1690893847 / 1000000) (92912657 / 6250000)
      (1486602517 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2859122 (-272) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1486 275 612 (328045753 / 100000) (65704009 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1486, right1486]
  decide +kernel

private theorem cell2867469 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((65704009 / 20000 : ℚ) : ℝ) ((164507437 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2867469 22 (423340067 / 250000) (1693360269 / 1000000) (1486894029 / 100000000)
      (743447017 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2867469 (-334) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1486 275 612 (65704009 / 20000) (164507437 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1486, right1486]
  decide +kernel

private theorem left1487 :
    midRow30.midSum true 1210 277 = 146735359441529375263024277155580057250828123372 := by
  exact ShortRow.mid_forward left1486 (k := 1486) (by decide) (by decide +kernel)

private theorem right1487 :
    midRow30.midSum false 1488 611 = -18952374426208958129256880307585815474834433792 := by
  exact ShortRow.mid_backward (k := 1487) (i := 611) right1486 (by decide +kernel)

private theorem cell2876191 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((164507437 / 50000 : ℚ) : ℝ) ((32950301 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2876191 22 (847966833 / 500000) (1695933667 / 1000000) (743598869 / 50000000)
      (1487197743 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2876191 (-127) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1487 276 611 (164507437 / 50000) (32950301 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1487, right1487]
  decide +kernel

private theorem cell2884808 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((32950301 / 10000 : ℚ) : ℝ) ((330004483 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2884808 22 (849236127 / 500000) (339694451 / 200000) (185937111 / 12500000)
      (1487496893 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2884808 (-137) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1487 276 611 (32950301 / 10000) (330004483 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1487, right1487]
  decide +kernel

private theorem cell2893673 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((330004483 / 100000 : ℚ) : ℝ) ((4131407 / 1250 : ℚ) : ℝ) := by
  have h :=
    cut_window 2893673 22 (1701079951 / 1000000) (106317497 / 62500) (371950929 / 25000000)
      (1487803721 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2893673 (-89) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1487 276 611 (330004483 / 100000) (4131407 / 1250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1487, right1487]
  decide +kernel

private theorem left1488 :
    midRow30.midSum true 1210 278 = 147360170951674872291835733415318831006834820540 := by
  exact ShortRow.mid_forward left1487 (k := 1487) (by decide) (by decide +kernel)

private theorem right1488 :
    midRow30.midSum false 1489 610 = -18744090689402111651459561867691281551178502008 := by
  exact ShortRow.mid_backward (k := 1488) (i := 610) right1487 (by decide +kernel)

private theorem cell2902670 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4131407 / 1250 : ℚ) : ℝ) ((331026009 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2902670 22 (340744479 / 200000) (425930599 / 250000) (744057077 / 50000000)
      (1488114159 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2902670 (-40) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1488 277 610 (4131407 / 1250) (331026009 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1488, right1488]
  decide +kernel

private theorem cell2911775 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((331026009 / 100000 : ℚ) : ℝ) ((331551923 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2911775 22 (1706392393 / 1000000) (853196197 / 500000) (1488427339 / 100000000)
      (93026709 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2911775 (-77) :=
    (fixedShort_ticks_25 psiTick_after_24).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1488 277 610 (331026009 / 100000) (331551923 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1488, right1488]
  decide +kernel

private theorem cell2921117 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((331551923 / 100000 : ℚ) : ℝ) ((41510677 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2921117 22 (341825511 / 200000) (427281889 / 250000) (1488747661 / 100000000)
      (744373833 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2921117 (-76) := (fixedShort_ticks_26 psiTick_after_25).2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1488 277 610 (331551923 / 100000) (41510677 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1488, right1488]
  decide +kernel

private theorem left1489 :
    midRow30.midSum true 1210 279 = 147982741251466845119957102486363406667817434368 := by
  exact ShortRow.mid_forward left1488 (k := 1488) (by decide) (by decide +kernel)

private theorem right1489 :
    midRow30.midSum false 1490 609 = -18536552381689056933467312775870669454980972764 := by
  exact ShortRow.mid_backward (k := 1489) (i := 609) right1488 (by decide +kernel)

private theorem cell2930608 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((41510677 / 12500 : ℚ) : ℝ) ((332622987 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2930608 22 (855950933 / 500000) (1711901867 / 1000000) (372268011 / 25000000)
      (1489072049 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2930608 (-54) := (fixedShort_ticks_26 psiTick_after_25).2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1489 278 609 (41510677 / 12500) (332622987 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1489, right1489]
  decide +kernel

private theorem cell2940188 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((332622987 / 100000 : ℚ) : ℝ) ((333173617 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2940188 22 (42867441 / 25000) (1714697641 / 1000000) (744699203 / 50000000)
      (1489398411 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2940188 (-139) := (fixedShort_ticks_26 psiTick_after_25).2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1489 278 609 (332622987 / 100000) (333173617 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1489, right1489]
  decide +kernel

/-- The fixed cuts on row 30 cover the closed interval from
3255.36822 to 3331.73617. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2815169 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3255.36822 3331.73617 := by
  have h := cell2815169 hrh
  have h := h.join (cell2821569 hrh)
  have h := h.join (cell2828384 hrh)
  have h := h.join (cell2835286 hrh)
  have h := h.join (cell2842882 hrh)
  have h := h.join (cell2850863 hrh)
  have h := h.join (cell2859122 hrh)
  have h := h.join (cell2867469 hrh)
  have h := h.join (cell2876191 hrh)
  have h := h.join (cell2884808 hrh)
  have h := h.join (cell2893673 hrh)
  have h := h.join (cell2902670 hrh)
  have h := h.join (cell2911775 hrh)
  have h := h.join (cell2921117 hrh)
  have h := h.join (cell2930608 hrh)
  have h := h.join (cell2940188 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
