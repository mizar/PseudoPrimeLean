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

/-! # Fixed cuts from 4409218 to 4616710 on row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1529 :
    midRow34.midSum true 1210 319 = 192086582466665365907092114755938827626613943928 := by
  decide +kernel

private theorem right1529 :
    midRow34.midSum false 1530 569 = -22548291268299062319555034047380664697983690696 := by
  decide +kernel

private theorem cell4409218 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((406665343 / 100000 : ℚ) : ℝ) ((407294973 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4409218 22 (2099813801 / 1000000) (1049906901 / 500000) (382480197 / 25000000)
      (1529920793 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4409218 (575) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1529 318 569 (406665343 / 100000) (407294973 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1529, right1529]
  decide +kernel

private theorem left1530 :
    midRow34.midSum true 1210 320 = 192843748045233930144441500786107883057491833232 := by
  exact ShortRow.mid_forward left1529 (k := 1529) (by decide) (by decide +kernel)

private theorem right1530 :
    midRow34.midSum false 1531 568 = -22295887858058773540747809005377127778106440128 := by
  exact ShortRow.mid_backward (k := 1530) (i := 568) right1529 (by decide +kernel)

private theorem cell4422984 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((407294973 / 100000 : ℚ) : ℝ) ((407948239 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4422984 22 (525772289 / 250000) (2103089157 / 1000000) (1530232511 / 100000000)
      (382558129 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4422984 (339) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1530 319 568 (407294973 / 100000) (407948239 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1530, right1530]
  decide +kernel

private theorem cell4437289 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((407948239 / 100000 : ℚ) : ℝ) ((204303583 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4437289 22 (6582773 / 3125) (2106487361 / 1000000) (765277707 / 50000000)
      (1530555419 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4437289 (271) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1530 319 568 (407948239 / 100000) (204303583 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1530, right1530]
  decide +kernel

private theorem cell4451742 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((204303583 / 50000 : ℚ) : ℝ) ((409288891 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4451742 22 (527478791 / 250000) (421983033 / 200000) (1530880601 / 100000000)
      (765440303 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4451742 (4) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1530 319 568 (204303583 / 50000) (409288891 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1530, right1530]
  decide +kernel

private theorem left1531 :
    midRow34.midSum true 1210 321 = 193598047741333858981534405487503644853883582780 := by
  exact ShortRow.mid_forward left1530 (k := 1530) (by decide) (by decide +kernel)

private theorem right1531 :
    midRow34.midSum false 1532 567 = -22044441413374780100158345944780348985485121032 := by
  exact ShortRow.mid_backward (k := 1531) (i := 567) right1530 (by decide +kernel)

private theorem cell4466719 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((409288891 / 100000 : ℚ) : ℝ) ((16398567 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4466719 22 (1056730689 / 500000) (2113461379 / 1000000) (1531216467 / 100000000)
      (191402059 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4466719 (20) := (fixedShort_ticks_35 psiTick_after_34).2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1531 320 567 (409288891 / 100000) (16398567 / 4000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1531, right1531]
  decide +kernel

private theorem cell4481580 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16398567 / 4000 : ℚ) : ℝ) ((12832476 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 4481580 22 (423394851 / 200000) (132310891 / 62500) (76577431 / 5000000)
      (12252389 / 800000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4481580 (-49) := (fixedShort_ticks_35 psiTick_after_34).2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1531 320 567 (16398567 / 4000) (12832476 / 3125) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1531, right1531]
  decide +kernel

private theorem cell4496461 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12832476 / 3125 : ℚ) : ℝ) ((411316157 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4496461 22 (2120486029 / 1000000) (212048603 / 100000) (765940059 / 50000000)
      (1531880123 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4496461 (-161) := (fixedShort_ticks_35 psiTick_after_34).2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1531 320 567 (12832476 / 3125) (411316157 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1531, right1531]
  decide +kernel

private theorem left1532 :
    midRow34.midSum true 1210 322 = 194349428812776493189246412607266505622496877392 := by
  exact ShortRow.mid_forward left1531 (k := 1531) (by decide) (by decide +kernel)

private theorem right1532 :
    midRow34.midSum false 1533 566 = -21793967869299366180692003579281557423255999860 := by
  exact ShortRow.mid_backward (k := 1532) (i := 566) right1531 (by decide +kernel)

private theorem cell4511407 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((411316157 / 100000 : ℚ) : ℝ) ((10299443 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 4511407 22 (2124007297 / 1000000) (1062003649 / 500000) (1532211961 / 100000000)
      (766105983 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4511407 (-113) := (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1532 321 566 (411316157 / 100000) (10299443 / 2500) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1532, right1532]
  decide +kernel

private theorem cell4526038 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10299443 / 2500 : ℚ) : ℝ) ((412607359 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4526038 22 (1063724353 / 500000) (2127448707 / 1000000) (383133937 / 25000000)
      (1532535753 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4526038 (94) := (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1532 321 566 (10299443 / 2500) (412607359 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1532, right1532]
  decide +kernel

private theorem cell4539986 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((412607359 / 100000 : ℚ) : ℝ) ((206607163 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4539986 22 (213072429 / 100000) (2130724291 / 1000000) (766421723 / 50000000)
      (1532843451 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4539986 (192) := (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1532 321 566 (412607359 / 100000) (206607163 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1532, right1532]
  decide +kernel

private theorem left1533 :
    midRow34.midSum true 1210 323 = 195097843047287663601702876191099493587121985308 := by
  exact ShortRow.mid_forward left1532 (k := 1532) (by decide) (by decide +kernel)

private theorem right1533 :
    midRow34.midSum false 1534 565 = -21544483296590588127927214941448434257836271128 := by
  exact ShortRow.mid_backward (k := 1533) (i := 565) right1532 (by decide +kernel)

private theorem cell4553451 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((206607163 / 50000 : ℚ) : ℝ) ((206903751 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4553451 22 (1066940837 / 500000) (85355267 / 40000) (766569797 / 50000000)
      (1533139599 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4553451 (183) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1533 322 565 (206607163 / 50000) (206903751 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1533, right1533]
  decide +kernel

private theorem cell4566630 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((206903751 / 50000 : ℚ) : ℝ) ((103598821 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4566630 22 (2136967477 / 1000000) (1068483739 / 500000) (306685721 / 20000000)
      (153342861 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4566630 (72) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1533 322 565 (206903751 / 50000) (103598821 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1533, right1533]
  decide +kernel

private theorem cell4579708 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((103598821 / 25000 : ℚ) : ℝ) ((414966503 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4579708 22 (2140025233 / 1000000) (1070012617 / 500000) (1533714577 / 100000000)
      (766857291 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4579708 (66) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1533 322 565 (103598821 / 25000) (414966503 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1533, right1533]
  decide +kernel

private theorem cell4592435 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((414966503 / 100000 : ℚ) : ℝ) ((103880193 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4592435 22 (2142996733 / 1000000) (1071498367 / 500000) (383498023 / 25000000)
      (1533992097 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4592435 (54) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1533 322 565 (414966503 / 100000) (103880193 / 25000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1533, right1533]
  decide +kernel

private theorem left1534 :
    midRow34.midSum true 1210 324 = 195843241822595606511957860950443690982363989512 := by
  exact ShortRow.mid_forward left1533 (k := 1533) (by decide) (by decide +kernel)

private theorem right1534 :
    midRow34.midSum false 1535 564 = -21296003756420758161964905620589207645226976180 := by
  exact ShortRow.mid_backward (k := 1534) (i := 564) right1533 (by decide +kernel)

private theorem cell4604801 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((103880193 / 25000 : ℚ) : ℝ) ((416053831 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4604801 22 (429176001 / 200000) (1072940003 / 500000) (1534260999 / 100000000)
      (383565251 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4604801 (79) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1534 323 564 (103880193 / 25000) (416053831 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1534, right1534]
  decide +kernel

private theorem cell4616710 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((416053831 / 100000 : ℚ) : ℝ) ((416566159 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4616710 22 (1074326533 / 500000) (2148653067 / 1000000) (767259643 / 50000000)
      (1534519291 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4616710 (94) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1534 323 564 (416053831 / 100000) (416566159 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1534, right1534]
  decide +kernel

/-- The fixed cuts on row 34 cover the closed interval from
4066.65343 to 4165.66159. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_4409218 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4066.65343 4165.66159 := by
  have h := cell4409218 hrh
  have h := h.join (cell4422984 hrh)
  have h := h.join (cell4437289 hrh)
  have h := h.join (cell4451742 hrh)
  have h := h.join (cell4466719 hrh)
  have h := h.join (cell4481580 hrh)
  have h := h.join (cell4496461 hrh)
  have h := h.join (cell4511407 hrh)
  have h := h.join (cell4526038 hrh)
  have h := h.join (cell4539986 hrh)
  have h := h.join (cell4553451 hrh)
  have h := h.join (cell4566630 hrh)
  have h := h.join (cell4579708 hrh)
  have h := h.join (cell4592435 hrh)
  have h := h.join (cell4604801 hrh)
  have h := h.join (cell4616710 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
