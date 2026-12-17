/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Fixed cuts from 3989295 to 4177936 on row 33 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1519 :
    midRow33.midSum true 1210 309 = 180307367984684969051500687863029970338808064240 := by
  decide +kernel

private theorem right1519 :
    midRow33.midSum false 1520 579 = -21485121282306751347046851349824143957368125092 := by
  decide +kernel

private theorem cell3989295 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((386962251 / 100000 : ℚ) : ℝ) ((15503773 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3989295 22 (1997321957 / 1000000) (998660979 / 500000) (759956253 / 50000000)
      (1519912511 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3989295 (144) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1519 308 579 (386962251 / 100000) (15503773 / 4000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1519, right1519]
  decide +kernel

private theorem left1520 :
    midRow33.midSum true 1210 310 = 181027895795105339312105564930346975557821972372 := by
  exact ShortRow.mid_forward left1519 (k := 1519) (by decide) (by decide +kernel)

private theorem right1520 :
    midRow33.midSum false 1521 578 = -21244930457505962709070948622582717964467809628 := by
  exact ShortRow.mid_backward (k := 1520) (i := 578) right1519 (by decide +kernel)

private theorem cell4002439 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15503773 / 4000 : ℚ) : ℝ) ((194111453 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4002439 22 (2000609657 / 1000000) (1000304829 / 500000) (760120723 / 50000000)
      (1520241451 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4002439 (191) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1520 309 578 (15503773 / 4000) (194111453 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1520, right1520]
  decide +kernel

private theorem cell4015533 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((194111453 / 50000 : ℚ) : ℝ) ((194425893 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4015533 22 (2003879487 / 1000000) (31310617 / 15625) (760284031 / 50000000)
      (1520568067 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4015533 (181) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1520 309 578 (194111453 / 50000) (194425893 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1520, right1520]
  decide +kernel

private theorem cell4028654 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((194425893 / 50000 : ℚ) : ℝ) ((389479137 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4028654 22 (501787679 / 250000) (2007150717 / 1000000) (760447143 / 50000000)
      (1520894291 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4028654 (171) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1520 309 578 (194425893 / 50000) (389479137 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1520, right1520]
  decide +kernel

private theorem left1521 :
    midRow33.midSum true 1210 311 = 181745703424108169616293482411904174793995676920 := by
  exact ShortRow.mid_forward left1520 (k := 1520) (by decide) (by decide +kernel)

private theorem right1521 :
    midRow33.midSum false 1522 577 = -21005648040809941275320868926117815688116262340 := by
  exact ShortRow.mid_backward (k := 1521) (i := 577) right1520 (by decide +kernel)

private theorem cell4041764 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((389479137 / 100000 : ℚ) : ℝ) ((390123151 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4041764 22 (2010413887 / 1000000) (31412717 / 15625) (190152397 / 12500000)
      (1521219181 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4041764 (-49) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1521 310 577 (389479137 / 100000) (390123151 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1521, right1521]
  decide +kernel

private theorem cell4055245 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((390123151 / 100000 : ℚ) : ℝ) ((195381297 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4055245 22 (125860243 / 62500) (2013763889 / 1000000) (380388041 / 25000000)
      (1521552169 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4055245 (-67) :=
    (fixedShort_ticks_32 psiTick_after_31).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1521 310 577 (390123151 / 100000) (195381297 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1521, right1521]
  decide +kernel

private theorem cell4068652 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((195381297 / 50000 : ℚ) : ℝ) ((391391361 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4068652 22 (2017089983 / 1000000) (31517031 / 15625) (1521882227 / 100000000)
      (190235279 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4068652 (-40) := (fixedShort_ticks_33 psiTick_after_32).2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1521 310 577 (195381297 / 50000) (391391361 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1521, right1521]
  decide +kernel

private theorem left1522 :
    midRow33.midSum true 1210 312 = 182460740481665146079096590344364351098510606276 := by
  exact ShortRow.mid_forward left1521 (k := 1521) (by decide) (by decide +kernel)

private theorem right1522 :
    midRow33.midSum false 1523 576 = -20767289173634978714847894027565540213358887380 := by
  exact ShortRow.mid_backward (k := 1522) (i := 576) right1521 (by decide +kernel)

private theorem cell4081858 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((391391361 / 100000 : ℚ) : ℝ) ((98005149 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4081858 22 (1010180429 / 500000) (2020360859 / 1000000) (1522206281 / 100000000)
      (761103143 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4081858 (-148) := (fixedShort_ticks_33 psiTick_after_32).2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1522 311 576 (391391361 / 100000) (98005149 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1522, right1522]
  decide +kernel

private theorem cell4095094 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((98005149 / 25000 : ℚ) : ℝ) ((392641543 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4095094 22 (101181693 / 50000) (2023633861 / 1000000) (76126501 / 5000000)
      (60901201 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4095094 (-183) := (fixedShort_ticks_33 psiTick_after_32).2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1522 311 576 (98005149 / 25000) (392641543 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1522, right1522]
  decide +kernel

private theorem cell4108177 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((392641543 / 100000 : ℚ) : ℝ) ((196622781 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4108177 22 (2026863833 / 1000000) (1013431917 / 500000) (1522848991 / 100000000)
      (380712249 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4108177 (-143) := (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1522 311 576 (392641543 / 100000) (196622781 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1522, right1522]
  decide +kernel

private theorem left1523 :
    midRow33.midSum true 1210 313 = 183172961156618708993293021369350548267266646876 := by
  exact ShortRow.mid_forward left1522 (k := 1522) (by decide) (by decide +kernel)

private theorem right1523 :
    midRow33.midSum false 1524 575 = -20529869126366928224426137451642254331238809164 := by
  exact ShortRow.mid_backward (k := 1523) (i := 575) right1522 (by decide +kernel)

private theorem cell4120924 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((196622781 / 50000 : ℚ) : ℝ) ((393821071 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4120924 22 (2030005911 / 1000000) (253750739 / 125000) (761579397 / 50000000)
      (1523158799 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4120924 (7) := (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1523 312 575 (196622781 / 50000) (393821071 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1523, right1523]
  decide +kernel

private theorem cell4133087 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((393821071 / 100000 : ℚ) : ℝ) ((12324057 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 4133087 22 (508249877 / 250000) (2032999509 / 1000000) (190431689 / 12500000)
      (1523453517 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4133087 (130) := (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1523 312 575 (393821071 / 100000) (12324057 / 3125) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1523, right1523]
  decide +kernel

private theorem cell4144701 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12324057 / 3125 : ℚ) : ℝ) ((394898283 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4144701 22 (1017926937 / 500000) (16286831 / 8000) (761867059 / 50000000)
      (1523734123 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4144701 (177) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1523 312 575 (12324057 / 3125) (394898283 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1523, right1523]
  decide +kernel

private theorem left1524 :
    midRow33.midSum true 1210 314 = 183882319248165105616601320275255181782167293364 := by
  exact ShortRow.mid_forward left1523 (k := 1523) (by decide) (by decide +kernel)

private theorem right1524 :
    midRow33.midSum false 1525 574 = -20293403140390031731369393417119062025500675196 := by
  exact ShortRow.mid_backward (k := 1524) (i := 574) right1523 (by decide +kernel)

private theorem cell4155902 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((394898283 / 100000 : ℚ) : ℝ) ((197707881 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4155902 22 (2038602953 / 1000000) (1019301477 / 500000) (1524004003 / 100000000)
      (190500501 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4155902 (117) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1524 313 574 (394898283 / 100000) (197707881 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1524, right1524]
  decide +kernel

private theorem cell4166884 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((197707881 / 50000 : ℚ) : ℝ) ((98983957 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4166884 22 (2041294687 / 1000000) (63790459 / 31250) (304853581 / 20000000)
      (152426791 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4166884 (-99) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1524 313 574 (197707881 / 50000) (98983957 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1524, right1524]
  decide +kernel

private theorem cell4177936 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((98983957 / 25000 : ℚ) : ℝ) ((991041 / 250 : ℚ) : ℝ) := by
  have h :=
    cut_window 4177936 22 (2044) (2044000001 / 1000000) (381133197 / 25000000)
      (1524532793 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4177936 (125) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_33_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_33_prefix le_rfl)) h
      hz 1524 313 574 (98983957 / 25000) (991041 / 250) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1524, right1524]
  decide +kernel

/-- The fixed cuts on row 33 cover the closed interval from
3869.62251 to 3964.164. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3989295 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3869.62251 3964.164 := by
  have h := cell3989295 hrh
  have h := h.join (cell4002439 hrh)
  have h := h.join (cell4015533 hrh)
  have h := h.join (cell4028654 hrh)
  have h := h.join (cell4041764 hrh)
  have h := h.join (cell4055245 hrh)
  have h := h.join (cell4068652 hrh)
  have h := h.join (cell4081858 hrh)
  have h := h.join (cell4095094 hrh)
  have h := h.join (cell4108177 hrh)
  have h := h.join (cell4120924 hrh)
  have h := h.join (cell4133087 hrh)
  have h := h.join (cell4144701 hrh)
  have h := h.join (cell4155902 hrh)
  have h := h.join (cell4166884 hrh)
  have h := h.join (cell4177936 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
