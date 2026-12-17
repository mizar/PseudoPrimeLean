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

/-! # Fixed cuts from 2087480 to 2178112 on row 27 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1455 :
    midRow27.midSum true 1210 245 = 117648806683985394738912779590444713652757686280 := by
  decide +kernel

private theorem right1455 :
    midRow27.midSum false 1456 643 = -16709604172700258984186251438247918715420698632 := by
  decide +kernel

private theorem cell2087480 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14036003 / 5000 : ℚ) : ℝ) ((35128747 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2087480 21 (722405703 / 500000) (1444811407 / 1000000) (1455146813 / 100000000)
      (727573409 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2087480 (-131) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1455 244 643 (14036003 / 5000) (35128747 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1455, right1455]
  decide +kernel

private theorem cell2092139 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((35128747 / 12500 : ℚ) : ℝ) ((281354079 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2092139 21 (361605707 / 250000) (1446422829 / 1000000) (181921219 / 12500000)
      (1455369757 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2092139 (-139) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1455 244 643 (35128747 / 12500) (281354079 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1455, right1455]
  decide +kernel

private theorem cell2097016 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((281354079 / 100000 : ℚ) : ℝ) ((70420219 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2097016 21 (144810773 / 100000) (1448107731 / 1000000) (1455602591 / 100000000)
      (363900649 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2097016 (-33) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1455 244 643 (281354079 / 100000) (70420219 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1455, right1455]
  decide +kernel

private theorem cell2101940 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((70420219 / 25000 : ℚ) : ℝ) ((282028277 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2101940 21 (1449806883 / 1000000) (362451721 / 250000) (727918563 / 50000000)
      (1455837131 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2101940 (-111) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1455 244 643 (70420219 / 25000) (282028277 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1455, right1455]
  decide +kernel

private theorem left1456 :
    midRow27.midSum true 1210 246 = 118190330308815455524695299722213880002960699320 := by
  exact ShortRow.mid_forward left1455 (k := 1455) (by decide) (by decide +kernel)

private theorem right1456 :
    midRow27.midSum false 1457 642 = -16529083033165318235404679146265699241385212688 := by
  exact ShortRow.mid_backward (k := 1456) (i := 642) right1455 (by decide +kernel)

private theorem cell2107180 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((282028277 / 100000 : ℚ) : ℝ) ((141199523 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2107180 21 (45362903 / 31250) (1451612897 / 1000000) (1456086109 / 100000000)
      (728043057 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2107180 (-217) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1456 245 642 (282028277 / 100000) (141199523 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1456, right1456]
  decide +kernel

private theorem cell2112781 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((141199523 / 50000 : ℚ) : ℝ) ((282769723 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2112781 21 (1453540849 / 1000000) (29070817 / 20000) (728175781 / 50000000)
      (1456351567 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2112781 (-86) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1456 245 642 (141199523 / 50000) (282769723 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1456, right1456]
  decide +kernel

private theorem cell2118387 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((282769723 / 100000 : ℚ) : ℝ) ((28316741 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2118387 21 (291093593 / 200000) (727733983 / 500000) (364154137 / 25000000)
      (1456616553 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2118387 (-237) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1456 245 642 (282769723 / 100000) (28316741 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1456, right1456]
  decide +kernel

private theorem cell2124410 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28316741 / 10000 : ℚ) : ℝ) ((141781347 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2124410 21 (1457535591 / 1000000) (182191949 / 125000) (291380093 / 20000000)
      (145690047 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2124410 (-92) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1456 245 642 (28316741 / 10000) (141781347 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1456, right1456]
  decide +kernel

private theorem left1457 :
    midRow27.midSum true 1210 247 = 118729998604834891791416915121783438262312541452 := by
  exact ShortRow.mid_forward left1456 (k := 1456) (by decide) (by decide +kernel)

private theorem right1457 :
    midRow27.midSum false 1458 641 = -16349180362095833198852790529329709914867131508 := by
  exact ShortRow.mid_backward (k := 1457) (i := 641) right1456 (by decide +kernel)

private theorem cell2130405 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((141781347 / 50000 : ℚ) : ℝ) ((283977769 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2130405 21 (182448837 / 125000) (1459590697 / 1000000) (182147783 / 12500000)
      (1457182269 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2130405 (-182) := (fixedShort_ticks_19 psiTick_after_18).2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1457 246 641 (141781347 / 50000) (283977769 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1457, right1457]
  decide +kernel

private theorem cell2136709 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((283977769 / 100000 : ℚ) : ℝ) ((284399701 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2136709 21 (146174861 / 100000) (1461748611 / 1000000) (1457477733 / 100000000)
      (728738869 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2136709 (-146) := (fixedShort_ticks_19 psiTick_after_18).2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1457 246 641 (283977769 / 100000) (284399701 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1457, right1457]
  decide +kernel

private theorem cell2143127 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((284399701 / 100000 : ℚ) : ℝ) ((284831837 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2143127 21 (36598557 / 25000) (1463942281 / 1000000) (1457777651 / 100000000)
      (182222207 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2143127 (-153) := (fixedShort_ticks_19 psiTick_after_18).2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1457 246 641 (284399701 / 100000) (284831837 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1457, right1457]
  decide +kernel

private theorem left1458 :
    midRow27.midSum true 1210 248 = 119267779365432242724850352531457364671254313664 := by
  exact ShortRow.mid_forward left1457 (k := 1457) (by decide) (by decide +kernel)

private theorem right1458 :
    midRow27.midSum false 1459 640 = -16169906895028957458023504220602045704608734976 := by
  exact ShortRow.mid_backward (k := 1458) (i := 640) right1457 (by decide +kernel)

private theorem cell2149711 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((284831837 / 100000 : ℚ) : ℝ) ((14263939 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2149711 21 (733094639 / 500000) (1466189279 / 1000000) (291616879 / 20000000)
      (3645211 / 250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2149711 (-216) := (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1458 247 640 (284831837 / 100000) (14263939 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1458, right1458]
  decide +kernel

private theorem cell2156530 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14263939 / 5000 : ℚ) : ℝ) ((35716843 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 2156530 21 (1468512853 / 1000000) (734256427 / 500000) (729200549 / 50000000)
      (1458401103 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2156530 (-230) := (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1458 247 640 (14263939 / 5000) (35716843 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1458, right1458]
  decide +kernel

private theorem cell2163498 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((35716843 / 12500 : ℚ) : ℝ) ((143107401 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2163498 21 (91930213 / 62500) (1470883409 / 1000000) (1458723689 / 100000000)
      (729361847 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2163498 (-410) := (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1458 247 640 (35716843 / 12500) (143107401 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1458, right1458]
  decide +kernel

private theorem left1459 :
    midRow27.midSum true 1210 249 = 119803640107740200305966249356041530156187658548 := by
  exact ShortRow.mid_forward left1458 (k := 1458) (by decide) (by decide +kernel)

private theorem right1459 :
    midRow27.midSum false 1460 639 = -15991271779264863605210941706491023084370013236 := by
  exact ShortRow.mid_backward (k := 1459) (i := 639) right1458 (by decide +kernel)

private theorem cell2170847 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((143107401 / 50000 : ℚ) : ℝ) ((71672149 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2170847 21 (184172431 / 125000) (1473379449 / 1000000) (291812559 / 20000000)
      (3647657 / 250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2170847 (-289) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1459 248 639 (143107401 / 50000) (71672149 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1459, right1459]
  decide +kernel

private theorem cell2178112 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((71672149 / 25000 : ℚ) : ℝ) ((287169373 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2178112 21 (147584281 / 100000) (1475842811 / 1000000) (729698449 / 50000000)
      (1459396903 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2178112 (-319) :=
    (fixedShort_ticks_19 psiTick_after_18).2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1459 248 639 (71672149 / 25000) (287169373 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1459, right1459]
  decide +kernel

/-- The fixed cuts on row 27 cover the closed interval from
2807.2006 to 2871.69373. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2087480 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2807.2006 2871.69373 := by
  have h := cell2087480 hrh
  have h := h.join (cell2092139 hrh)
  have h := h.join (cell2097016 hrh)
  have h := h.join (cell2101940 hrh)
  have h := h.join (cell2107180 hrh)
  have h := h.join (cell2112781 hrh)
  have h := h.join (cell2118387 hrh)
  have h := h.join (cell2124410 hrh)
  have h := h.join (cell2130405 hrh)
  have h := h.join (cell2136709 hrh)
  have h := h.join (cell2143127 hrh)
  have h := h.join (cell2149711 hrh)
  have h := h.join (cell2156530 hrh)
  have h := h.join (cell2163498 hrh)
  have h := h.join (cell2170847 hrh)
  have h := h.join (cell2178112 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
