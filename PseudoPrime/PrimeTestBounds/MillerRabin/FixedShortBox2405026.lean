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

/-! # Fixed cuts from 2405026 to 2512390 on row 28 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1469 :
    midRow28.midSum true 1210 259 = 128766820483223191990693245877402523005716817212 := by
  decide +kernel

private theorem right1469 :
    midRow28.midSum false 1470 629 = -16798946165187108091821789368971667298721145884 := by
  decide +kernel

private theorem cell2405026 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((37638469 / 12500 : ℚ) : ℝ) ((301572111 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2405026 21 (48462957 / 31250) (12406517 / 8000) (11754457 / 800000)
      (146930713 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2405026 (123) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1469 258 629 (37638469 / 12500) (301572111 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1469, right1469]
  decide +kernel

private theorem cell2412521 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((301572111 / 100000 : ℚ) : ℝ) ((9438238 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 2412521 21 (48538413 / 31250) (1553229217 / 1000000) (1469618279 / 100000000)
      (367404571 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2412521 (289) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1469 258 629 (301572111 / 100000) (9438238 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1469, right1469]
  decide +kernel

private theorem cell2419820 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9438238 / 3125 : ℚ) : ℝ) ((151246933 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2419820 21 (1555577063 / 1000000) (194447133 / 125000) (1469920369 / 100000000)
      (734960187 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2419820 (115) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1469 258 629 (9438238 / 3125) (151246933 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1469, right1469]
  decide +kernel

private theorem left1470 :
    midRow28.midSum true 1210 260 = 129328054243236580029045563665833208863505098808 := by
  exact ShortRow.mid_forward left1469 (k := 1469) (by decide) (by decide +kernel)

private theorem right1470 :
    midRow28.midSum false 1471 628 = -16611853374278408389747808154264843694135589056 := by
  exact ShortRow.mid_backward (k := 1470) (i := 628) right1469 (by decide +kernel)

private theorem cell2427433 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((151246933 / 50000 : ℚ) : ℝ) ((302960437 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2427433 21 (1558022143 / 1000000) (24344096 / 15625) (294046897 / 20000000)
      (147023449 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2427433 (160) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1470 259 628 (151246933 / 50000) (302960437 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1470, right1470]
  decide +kernel

private theorem cell2434998 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((302960437 / 100000 : ℚ) : ℝ) ((12136731 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2434998 21 (390112003 / 250000) (1560448013 / 1000000) (1470545647 / 100000000)
      (367636413 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2434998 (245) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1470 259 628 (302960437 / 100000) (12136731 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1470, right1470]
  decide +kernel

private theorem cell2442434 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12136731 / 4000 : ℚ) : ℝ) ((303865799 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2442434 21 (312565769 / 200000) (781414423 / 500000) (735425281 / 50000000)
      (1470850567 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2442434 (335) :=
    (fixedShort_ticks_21 psiTick_after_20).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1470 259 628 (12136731 / 4000) (303865799 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1470, right1470]
  decide +kernel

private theorem left1471 :
    midRow28.midSum true 1210 261 = 129887186371202039684121854705240839513539261284 := by
  exact ShortRow.mid_forward left1470 (k := 1470) (by decide) (by decide +kernel)

private theorem right1471 :
    midRow28.midSum false 1472 627 = -16425462822491540555790773909675337483890349420 := by
  exact ShortRow.mid_backward (k := 1471) (i := 627) right1470 (by decide +kernel)

private theorem cell2449713 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((303865799 / 100000 : ℚ) : ℝ) ((30431513 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2449713 21 (782577951 / 500000) (1565155903 / 1000000) (1471148141 / 100000000)
      (735574073 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2449713 (286) := (fixedShort_ticks_22 psiTick_after_21).2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1471 260 627 (303865799 / 100000) (30431513 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1471, right1471]
  decide +kernel

private theorem cell2457032 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((30431513 / 10000 : ℚ) : ℝ) ((152383821 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2457032 21 (195936533 / 125000) (313498453 / 200000) (294289293 / 20000000)
      (147144647 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2457032 (210) := (fixedShort_ticks_22 psiTick_after_21).2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1471 260 627 (30431513 / 10000) (152383821 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1471, right1471]
  decide +kernel

private theorem cell2464414 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((152383821 / 50000 : ℚ) : ℝ) ((152609863 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2464414 21 (313969043 / 200000) (49057663 / 31250) (735873229 / 50000000)
      (1471746463 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2464414 (159) := (fixedShort_ticks_22 psiTick_after_21).2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1471 260 627 (152383821 / 50000) (152609863 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1471, right1471]
  decide +kernel

private theorem left1472 :
    midRow28.midSum true 1210 262 = 130444176637310447430039070094643411329315510452 := by
  exact ShortRow.mid_forward left1471 (k := 1471) (by decide) (by decide +kernel)

private theorem right1472 :
    midRow28.midSum false 1473 626 = -16239786250283428331457194651529285650146879340 := by
  exact ShortRow.mid_backward (k := 1472) (i := 626) right1471 (by decide +kernel)

private theorem cell2471800 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((152609863 / 50000 : ℚ) : ℝ) ((305661539 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2471800 21 (393048979 / 250000) (1572195917 / 1000000) (368011429 / 25000000)
      (1472045721 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2471800 (199) := (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1472 261 626 (152609863 / 50000) (305661539 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1472, right1472]
  decide +kernel

private theorem cell2479029 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((305661539 / 100000 : ℚ) : ℝ) ((306084591 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2479029 21 (1574493251 / 1000000) (393623313 / 250000) (368084437 / 25000000)
      (1472337753 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2479029 (319) := (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1472 261 626 (305661539 / 100000) (306084591 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1472, right1472]
  decide +kernel

private theorem cell2485961 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((306084591 / 100000 : ℚ) : ℝ) ((76624053 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2485961 21 (788346529 / 500000) (1576693059 / 1000000) (184077123 / 12500000)
      (1472616989 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2485961 (354) := (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1472 261 626 (306084591 / 100000) (76624053 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1472, right1472]
  decide +kernel

private theorem cell2492715 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((76624053 / 25000 : ℚ) : ℝ) ((306901101 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2492715 21 (157883343 / 100000) (1578833431 / 1000000) (1472888301 / 100000000)
      (736444153 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2492715 (331) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1472 261 626 (76624053 / 25000) (306901101 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1472, right1472]
  decide +kernel

private theorem left1473 :
    midRow28.midSum true 1210 263 = 130998989520026400272416040881995953594487880424 := by
  exact ShortRow.mid_forward left1472 (k := 1472) (by decide) (by decide +kernel)

private theorem right1473 :
    midRow28.midSum false 1474 625 = -16054835498165872691234514250608288676609141048 := by
  exact ShortRow.mid_backward (k := 1473) (i := 625) right1472 (by decide +kernel)

private theorem cell2499367 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((306901101 / 100000 : ℚ) : ℝ) ((61459247 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2499367 21 (316187729 / 200000) (790469323 / 500000) (1473154803 / 100000000)
      (184144351 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2499367 (331) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1473 262 625 (306901101 / 100000) (61459247 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1473, right1473]
  decide +kernel

private theorem cell2505868 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((61459247 / 20000 : ℚ) : ℝ) ((15384607 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2505868 21 (1582993367 / 1000000) (197874171 / 125000) (1473414571 / 100000000)
      (92088411 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2505868 (212) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1473 262 625 (61459247 / 20000) (15384607 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1473, right1473]
  decide +kernel

private theorem cell2512390 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15384607 / 5000 : ℚ) : ℝ) ((308071421 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2512390 21 (1585052049 / 1000000) (31701041 / 20000) (736837251 / 50000000)
      (1473674507 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2512390 (269) :=
    (fixedShort_ticks_22 psiTick_after_21).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_28_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_28_prefix le_rfl)) h
      hz 1473 262 625 (15384607 / 5000) (308071421 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1473, right1473]
  decide +kernel

/-- The fixed cuts on row 28 cover the closed interval from
3011.07752 to 3080.71421. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2405026 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3011.07752 3080.71421 := by
  have h := cell2405026 hrh
  have h := h.join (cell2412521 hrh)
  have h := h.join (cell2419820 hrh)
  have h := h.join (cell2427433 hrh)
  have h := h.join (cell2434998 hrh)
  have h := h.join (cell2442434 hrh)
  have h := h.join (cell2449713 hrh)
  have h := h.join (cell2457032 hrh)
  have h := h.join (cell2464414 hrh)
  have h := h.join (cell2471800 hrh)
  have h := h.join (cell2479029 hrh)
  have h := h.join (cell2485961 hrh)
  have h := h.join (cell2492715 hrh)
  have h := h.join (cell2499367 hrh)
  have h := h.join (cell2505868 hrh)
  have h := h.join (cell2512390 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
