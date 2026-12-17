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

/-! # Fixed cuts from 3113347 to 3248034 on row 31 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1495 :
    midRow31.midSum true 1210 285 = 155653417853343831288206661839876112758470238956 := by
  decide +kernel

private theorem right1495 :
    midRow31.midSum false 1496 603 = -20366142301462216615024646445992251989405786176 := by
  decide +kernel

private theorem cell3113347 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((34219307 / 10000 : ℚ) : ℝ) ((342550713 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3113347 22 (441116977 / 250000) (1764467909 / 1000000) (1495120889 / 100000000)
      (747560447 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3113347 (179) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1495 284 603 (34219307 / 10000) (342550713 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1495, right1495]
  decide +kernel

private theorem cell3119915 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((342550713 / 100000 : ℚ) : ℝ) ((68587871 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3119915 22 (110395507 / 62500) (1766328113 / 1000000) (1495331629 / 100000000)
      (747665817 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3119915 (28) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1495 284 603 (342550713 / 100000) (68587871 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1495, right1495]
  decide +kernel

private theorem cell3127059 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((68587871 / 20000 : ℚ) : ℝ) ((17166679 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3127059 22 (176834923 / 100000) (1768349231 / 1000000) (373890087 / 25000000)
      (1495560353 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3127059 (136) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1495 284 603 (68587871 / 20000) (17166679 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1495, right1495]
  decide +kernel

private theorem cell3134314 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17166679 / 5000 : ℚ) : ℝ) ((343753759 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3134314 22 (1770399389 / 1000000) (177039939 / 100000) (747896043 / 50000000)
      (1495792091 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3134314 (35) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1495 284 603 (17166679 / 5000) (343753759 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1495, right1495]
  decide +kernel

private theorem left1496 :
    midRow31.midSum true 1210 286 = 156315049396139549851185621653574286355657410096 := by
  exact ShortRow.mid_forward left1495 (k := 1495) (by decide) (by decide +kernel)

private theorem right1496 :
    midRow31.midSum false 1497 602 = -20145585163812619026614738852352184764187806504 := by
  exact ShortRow.mid_backward (k := 1496) (i := 602) right1495 (by decide +kernel)

private theorem cell3142057 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((343753759 / 100000 : ℚ) : ℝ) ((86043809 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3142057 22 (354516967 / 200000) (443146209 / 250000) (1496038821 / 100000000)
      (748019413 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3142057 (183) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1496 285 602 (343753759 / 100000) (86043809 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1496, right1496]
  decide +kernel

private theorem cell3149833 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((86043809 / 25000 : ℚ) : ℝ) ((172305669 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3149833 22 (1774776887 / 1000000) (221847111 / 125000) (1496285997 / 100000000)
      (748143001 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3149833 (189) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1496 285 602 (86043809 / 25000) (172305669 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1496, right1496]
  decide +kernel

private theorem cell3157888 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((172305669 / 50000 : ℚ) : ℝ) ((345084127 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3157888 22 (1777044737 / 1000000) (888522369 / 500000) (748270699 / 50000000)
      (1496541403 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3157888 (-32) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1496 285 602 (172305669 / 50000) (345084127 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1496, right1496]
  decide +kernel

private theorem cell3166634 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((345084127 / 100000 : ℚ) : ℝ) ((345568191 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3166634 22 (1779503863 / 1000000) (222437983 / 125000) (1496817973 / 100000000)
      (748408989 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3166634 (5) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1496 285 602 (345084127 / 100000) (345568191 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1496, right1496]
  decide +kernel

private theorem left1497 :
    midRow31.midSum true 1210 287 = 156974402498069638096564224657590316099078894448 := by
  exact ShortRow.mid_forward left1496 (k := 1496) (by decide) (by decide +kernel)

private theorem right1497 :
    midRow31.midSum false 1498 601 = -19925787532041316600156491572267728822417477964 := by
  exact ShortRow.mid_backward (k := 1497) (i := 601) right1496 (by decide +kernel)

private theorem cell3175600 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((345568191 / 100000 : ℚ) : ℝ) ((69213101 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3175600 22 (445505331 / 250000) (71280853 / 40000) (187137589 / 12500000)
      (1497100717 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3175600 (13) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1497 286 601 (345568191 / 100000) (69213101 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1497, right1497]
  decide +kernel

private theorem cell3184825 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((69213101 / 20000 : ℚ) : ℝ) ((346573887 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3184825 22 (8923039 / 5000) (1784607801 / 1000000) (374347697 / 25000000)
      (1497390793 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3184825 (35) :=
    (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1497 286 601 (69213101 / 20000) (346573887 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1497, right1497]
  decide +kernel

private theorem cell3194269 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((346573887 / 100000 : ℚ) : ℝ) ((347104237 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3194269 22 (8936259 / 5000) (1787251801 / 1000000) (9360543 / 625000)
      (299537377 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3194269 (-64) := (fixedShort_ticks_28 psiTick_after_27).2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1497 286 601 (346573887 / 100000) (347104237 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1497, right1497]
  decide +kernel

private theorem cell3204136 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((347104237 / 100000 : ℚ) : ℝ) ((69533913 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3204136 22 (358002011 / 200000) (223751257 / 125000) (1497995301 / 100000000)
      (748997653 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3204136 (-305) := (fixedShort_ticks_28 psiTick_after_27).2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1497 286 601 (347104237 / 100000) (69533913 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1497, right1497]
  decide +kernel

private theorem left1498 :
    midRow31.midSum true 1210 288 = 157631437693049428105652074300860728271992073436 := by
  exact ShortRow.mid_forward left1497 (k := 1497) (by decide) (by decide +kernel)

private theorem right1498 :
    midRow31.midSum false 1499 600 = -19706762561509865276836723023764940712305628420 := by
  exact ShortRow.mid_backward (k := 1498) (i := 600) right1497 (by decide +kernel)

private theorem cell3214670 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((69533913 / 20000 : ℚ) : ℝ) ((6964951 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3214670 22 (896475041 / 500000) (1792950083 / 1000000) (374580881 / 25000000)
      (1498323529 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3214670 (-328) := (fixedShort_ticks_28 psiTick_after_27).2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1498 287 600 (69533913 / 20000) (6964951 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1498, right1498]
  decide +kernel

private theorem cell3225459 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6964951 / 2000 : ℚ) : ℝ) ((174420957 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3225459 22 (1795956291 / 1000000) (448989073 / 250000) (74932929 / 5000000)
      (299731717 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3225459 (-403) := (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1498 287 600 (6964951 / 2000) (174420957 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1498, right1498]
  decide +kernel

private theorem left1499 :
    midRow31.midSum true 1210 289 = 158286115176592733586105950802604293052024916916 := by
  exact ShortRow.mid_forward left1498 (k := 1498) (by decide) (by decide +kernel)

private theorem right1499 :
    midRow31.midSum false 1500 599 = -19488521849788919286308735937459495032325712764 := by
  exact ShortRow.mid_backward (k := 1499) (i := 599) right1498 (by decide +kernel)

private theorem cell3236572 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((174420957 / 50000 : ℚ) : ℝ) ((174726939 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3236572 22 (71961901 / 40000) (899523763 / 500000) (46843829 / 3125000)
      (1499002533 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3236572 (-507) := (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1499 288 599 (174420957 / 50000) (174726939 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1499, right1499]
  decide +kernel

private theorem cell3248034 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((174726939 / 50000 : ℚ) : ℝ) ((350069171 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3248034 22 (450557571 / 250000) (360446057 / 200000) (749678021 / 50000000)
      (1499356047 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3248034 (-481) := (fixedShort_ticks_28 psiTick_after_27).2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1499 288 599 (174726939 / 50000) (350069171 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1499, right1499]
  decide +kernel

/-- The fixed cuts on row 31 cover the closed interval from
3421.9307 to 3500.69171. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3113347 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3421.9307 3500.69171 := by
  have h := cell3113347 hrh
  have h := h.join (cell3119915 hrh)
  have h := h.join (cell3127059 hrh)
  have h := h.join (cell3134314 hrh)
  have h := h.join (cell3142057 hrh)
  have h := h.join (cell3149833 hrh)
  have h := h.join (cell3157888 hrh)
  have h := h.join (cell3166634 hrh)
  have h := h.join (cell3175600 hrh)
  have h := h.join (cell3184825 hrh)
  have h := h.join (cell3194269 hrh)
  have h := h.join (cell3204136 hrh)
  have h := h.join (cell3214670 hrh)
  have h := h.join (cell3225459 hrh)
  have h := h.join (cell3236572 hrh)
  have h := h.join (cell3248034 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
