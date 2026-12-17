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

/-! # Fixed cuts from 3609923 to 3778647 on row 32 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1509 :
    midRow32.midSum true 1210 299 = 169043541196419828933046137015887804989035331144 := by
  decide +kernel

private theorem right1509 :
    midRow32.midSum false 1510 589 = -20462015066166118630743519063634192560704756884 := by
  decide +kernel

private theorem cell3609923 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((92061973 / 25000 : ℚ) : ℝ) ((92208871 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3609923 22 (237497467 / 125000) (1899979737 / 1000000) (754959849 / 50000000)
      (1509919703 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3609923 (223) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1509 298 589 (92061973 / 25000) (92208871 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1509, right1509]
  decide +kernel

private theorem left1510 :
    midRow32.midSum true 1210 300 = 169729045685218737036867621968724049797515928500 := by
  exact ShortRow.mid_forward left1509 (k := 1509) (by decide) (by decide +kernel)

private theorem right1510 :
    midRow32.midSum false 1511 588 = -20233498685418492679517274341577307723363703048 := by
  exact ShortRow.mid_backward (k := 1510) (i := 588) right1509 (by decide +kernel)

private theorem cell3621546 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((92208871 / 25000 : ℚ) : ℝ) ((92358097 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3621546 22 (380607199 / 200000) (475758999 / 250000) (755120577 / 50000000)
      (1510241159 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3621546 (137) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1510 299 588 (92208871 / 25000) (92358097 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1510, right1510]
  decide +kernel

private theorem cell3633372 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((92358097 / 25000 : ℚ) : ℝ) ((185024981 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3633372 22 (1906140603 / 1000000) (476535151 / 250000) (5900653 / 390625)
      (1510567173 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3633372 (-85) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1510 299 588 (92358097 / 25000) (185024981 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1510, right1510]
  decide +kernel

private theorem cell3645628 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((185024981 / 50000 : ℚ) : ℝ) ((185322777 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3645628 22 (1909352769 / 1000000) (190935277 / 100000) (1510903917 / 100000000)
      (755451961 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3645628 (119) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1510 299 588 (185024981 / 50000) (185322777 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1510, right1510]
  decide +kernel

private theorem left1511 :
    midRow32.midSum true 1210 301 = 170411967360487535508628033061121467866305886920 := by
  exact ShortRow.mid_forward left1510 (k := 1510) (by decide) (by decide +kernel)

private theorem right1511 :
    midRow32.midSum false 1512 587 = -20005844926031686423251798988786157303711794956 := by
  exact ShortRow.mid_backward (k := 1511) (i := 587) right1510 (by decide +kernel)

private theorem cell3657468 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((185322777 / 50000 : ℚ) : ℝ) ((185610831 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3657468 22 (1912450783 / 1000000) (59764087 / 31250) (377807041 / 25000000)
      (1511228169 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3657468 (281) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1511 300 587 (185322777 / 50000) (185610831 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1511, right1511]
  decide +kernel

private theorem cell3668938 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((185610831 / 50000 : ℚ) : ℝ) ((371783817 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3668938 22 (957723603 / 500000) (1915447207 / 1000000) (755770639 / 50000000)
      (1511541283 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3668938 (370) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1511 300 587 (185610831 / 50000) (371783817 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1511, right1511]
  decide +kernel

private theorem cell3680148 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((371783817 / 100000 : ℚ) : ℝ) ((186186923 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3680148 22 (119898199 / 62500) (383674237 / 200000) (30236927 / 2000000)
      (302369271 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3680148 (4) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1511 300 587 (371783817 / 100000) (186186923 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1511, right1511]
  decide +kernel

private theorem left1512 :
    midRow32.midSum true 1210 302 = 171092258081508573152214739908691484808150256752 := by
  exact ShortRow.mid_forward left1511 (k := 1511) (by decide) (by decide +kernel)

private theorem right1512 :
    midRow32.midSum false 1513 586 = -19779068177083458033050134979187754459755772084 := by
  exact ShortRow.mid_backward (k := 1512) (i := 586) right1511 (by decide +kernel)

private theorem cell3691932 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((186186923 / 50000 : ℚ) : ℝ) ((93236259 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3691932 22 (480360021 / 250000) (384288017 / 200000) (1512166043 / 100000000)
      (47255189 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3691932 (109) :=
    (fixedShort_ticks_30 psiTick_after_29).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1512 301 586 (186186923 / 50000) (93236259 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1512, right1512]
  decide +kernel

private theorem cell3703358 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((93236259 / 25000 : ℚ) : ℝ) ((186758047 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3703358 22 (962205539 / 500000) (1924411079 / 1000000) (1512475051 / 100000000)
      (94529691 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3703358 (3) := (fixedShort_ticks_31 psiTick_after_30).2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1512 301 586 (93236259 / 25000) (186758047 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1512, right1512]
  decide +kernel

private theorem cell3714799 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((186758047 / 50000 : ℚ) : ℝ) ((374070761 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3714799 22 (240922673 / 125000) (385476277 / 200000) (151278351 / 10000000)
      (302556703 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3714799 (53) := (fixedShort_ticks_31 psiTick_after_30).2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1512 301 586 (186758047 / 50000) (374070761 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1512, right1512]
  decide +kernel

private theorem left1513 :
    midRow32.midSum true 1210 303 = 171769874313315333469797164483465643978037831620 := by
  exact ShortRow.mid_forward left1512 (k := 1512) (by decide) (by decide +kernel)

private theorem right1513 :
    midRow32.midSum false 1514 585 = -19553182950229312972924182023293711886678697332 := by
  exact ShortRow.mid_backward (k := 1513) (i := 585) right1512 (by decide +kernel)

private theorem cell3725929 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((374070761 / 100000 : ℚ) : ℝ) ((187309401 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3725929 22 (1930266561 / 1000000) (965133281 / 500000) (60523307 / 4000000)
      (37827067 / 2500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3725929 (-13) := (fixedShort_ticks_31 psiTick_after_30).2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1513 302 585 (374070761 / 100000) (187309401 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1513, right1513]
  decide +kernel

private theorem cell3736942 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((187309401 / 50000 : ℚ) : ℝ) ((375173327 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3736942 22 (1933117171 / 1000000) (483279293 / 250000) (189172227 / 12500000)
      (1513377821 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3736942 (-233) := (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1513 302 585 (187309401 / 50000) (375173327 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1513, right1513]
  decide +kernel

private theorem cell3748101 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((375173327 / 100000 : ℚ) : ℝ) ((375690701 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3748101 22 (1936001291 / 1000000) (484000323 / 250000) (94604749 / 6250000)
      (1513675989 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3748101 (-4) := (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1513 302 585 (375173327 / 100000) (375690701 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1513, right1513]
  decide +kernel

private theorem cell3758529 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((375690701 / 100000 : ℚ) : ℝ) ((37620827 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3758529 22 (9693463 / 5000) (1938692601 / 1000000) (1513953819 / 100000000)
      (47311057 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3758529 (-177) := (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1513 302 585 (375690701 / 100000) (37620827 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1513, right1513]
  decide +kernel

private theorem left1514 :
    midRow32.midSum true 1210 304 = 172444772150606080618947309242339125364965779016 := by
  exact ShortRow.mid_forward left1513 (k := 1513) (by decide) (by decide +kernel)

private theorem right1514 :
    midRow32.midSum false 1515 584 = -19328203715451911194984449952684642141614803924 := by
  exact ShortRow.mid_backward (k := 1514) (i := 584) right1513 (by decide +kernel)

private theorem cell3768974 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((37620827 / 10000 : ℚ) : ℝ) ((94171729 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3768974 22 (1941384557 / 1000000) (970692279 / 500000) (302846267 / 20000000)
      (75711567 / 5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3768974 (56) := (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1514 303 584 (37620827 / 10000) (94171729 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1514, right1514]
  decide +kernel

private theorem cell3778647 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((94171729 / 25000 : ℚ) : ℝ) ((377144387 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3778647 22 (121492139 / 62500) (77754969 / 40000) (757243827 / 50000000)
      (1514487659 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3778647 (101) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1514 303 584 (94171729 / 25000) (377144387 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1514, right1514]
  decide +kernel

/-- The fixed cuts on row 32 cover the closed interval from
3682.47892 to 3771.44387. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3609923 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3682.47892 3771.44387 := by
  have h := cell3609923 hrh
  have h := h.join (cell3621546 hrh)
  have h := h.join (cell3633372 hrh)
  have h := h.join (cell3645628 hrh)
  have h := h.join (cell3657468 hrh)
  have h := h.join (cell3668938 hrh)
  have h := h.join (cell3680148 hrh)
  have h := h.join (cell3691932 hrh)
  have h := h.join (cell3703358 hrh)
  have h := h.join (cell3714799 hrh)
  have h := h.join (cell3725929 hrh)
  have h := h.join (cell3736942 hrh)
  have h := h.join (cell3748101 hrh)
  have h := h.join (cell3758529 hrh)
  have h := h.join (cell3768974 hrh)
  have h := h.join (cell3778647 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
