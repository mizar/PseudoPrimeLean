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

/-! # Fixed cuts from 1194390 to 1249107 on row 21 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1399 :
    midRow21.midSum true 1210 189 = 74021245456239848502834081656841429815680645212 := by
  decide +kernel

private theorem right1399 :
    midRow21.midSum false 1400 699 = -11969586406338950863088120349794599424840059172 := by
  decide +kernel

private theorem cell1194390 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6656597 / 3125 : ℚ) : ℝ) ((26672129 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1194390 20 (136610189 / 125000) (1092881513 / 1000000) (1399314613 / 100000000)
      (699657309 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1194390 (-547) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1399 188 699 (6656597 / 3125) (26672129 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1399, right1399]
  decide +kernel

private theorem cell1198550 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26672129 / 12500 : ℚ) : ℝ) ((213743151 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1198550 20 (1094783083 / 1000000) (273695771 / 250000) (1399662303 / 100000000)
      (349915577 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1198550 (-523) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1399 188 699 (26672129 / 12500) (213743151 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1399, right1399]
  decide +kernel

private theorem left1400 :
    midRow21.midSum true 1210 190 = 74417286605859406867550251243167205836464929000 := by
  exact ShortRow.mid_forward left1399 (k := 1399) (by decide) (by decide +kernel)

private theorem right1400 :
    midRow21.midSum false 1401 698 = -11837557853206034567423754387429143348210853940 := by
  exact ShortRow.mid_backward (k := 1400) (i := 698) right1399 (by decide +kernel)

private theorem cell1202719 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((213743151 / 100000 : ℚ) : ℝ) ((42819189 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1202719 20 (54834273 / 50000) (1096685461 / 1000000) (21875149 / 1562500)
      (1400009541 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1202719 (-371) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1400 189 698 (213743151 / 100000) (42819189 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1400, right1400]
  decide +kernel

private theorem cell1206743 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42819189 / 20000 : ℚ) : ℝ) ((26804619 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1206743 20 (1098518547 / 1000000) (274629637 / 250000) (1400343553 / 100000000)
      (700171779 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1206743 (-245) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1400 189 698 (42819189 / 20000) (26804619 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1400, right1400]
  decide +kernel

private theorem cell1210639 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26804619 / 12500 : ℚ) : ℝ) ((21475999 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1210639 20 (68768151 / 62500) (1100290417 / 1000000) (280133177 / 20000000)
      (140066589 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1210639 (-64) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1400 189 698 (26804619 / 12500) (21475999 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1400, right1400]
  decide +kernel

private theorem cell1214335 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((21475999 / 10000 : ℚ) : ℝ) ((215097563 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1214335 20 (275492173 / 250000) (1101968693 / 1000000) (1400970713 / 100000000)
      (700485359 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1214335 (-231) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1400 189 698 (21475999 / 10000) (215097563 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1400, right1400]
  decide +kernel

private theorem left1401 :
    midRow21.midSum true 1210 191 = 74811874046006158137468921260113517935891409976 := by
  exact ShortRow.mid_forward left1400 (k := 1400) (by decide) (by decide +kernel)

private theorem right1401 :
    midRow21.midSum false 1402 697 = -11706015594292719068065454672825745322159481756 := by
  exact ShortRow.mid_backward (k := 1401) (i := 697) right1400 (by decide +kernel)

private theorem cell1218204 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((215097563 / 100000 : ℚ) : ℝ) ((215439199 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1218204 20 (1103722791 / 1000000) (137965349 / 125000) (700644409 / 50000000)
      (1401288823 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1218204 (-299) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1401 190 697 (215097563 / 100000) (215439199 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1401, right1401]
  decide +kernel

private theorem cell1222126 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((215439199 / 100000 : ℚ) : ℝ) ((215767941 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1222126 20 (1105498077 / 1000000) (552749039 / 500000) (5606441 / 400000)
      (280322051 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1222126 (-199) := (fixedShort_ticks_06 psiTick_after_05).2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1401 190 697 (215439199 / 100000) (215767941 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1401, right1401]
  decide +kernel

private theorem cell1225906 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((215767941 / 100000 : ℚ) : ℝ) ((216089721 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1225906 20 (553603197 / 500000) (221441279 / 200000) (140191907 / 10000000)
      (56076763 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1225906 (-169) := (fixedShort_ticks_06 psiTick_after_05).2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1401 190 697 (215767941 / 100000) (216089721 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1401, right1401]
  decide +kernel

private theorem left1402 :
    midRow21.midSum true 1210 192 = 75204978103586355644470937560269576221471356136 := by
  exact ShortRow.mid_forward left1401 (k := 1401) (by decide) (by decide +kernel)

private theorem right1402 :
    midRow21.midSum false 1403 696 = -11574967821691832978427986689377465338758440444 := by
  exact ShortRow.mid_backward (k := 1402) (i := 696) right1401 (by decide +kernel)

private theorem cell1229611 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((216089721 / 100000 : ℚ) : ℝ) ((216409773 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1229611 20 (554439131 / 500000) (1108878263 / 1000000) (1402220839 / 100000000)
      (350555211 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1229611 (-203) := (fixedShort_ticks_06 psiTick_after_05).2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1402 191 696 (216089721 / 100000) (216409773 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1402, right1402]
  decide +kernel

private theorem cell1233302 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((216409773 / 100000 : ℚ) : ℝ) ((43342521 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1233302 20 (1110541309 / 1000000) (111054131 / 100000) (701260283 / 50000000)
      (1402520571 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1233302 (-81) := (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1402 191 696 (216409773 / 100000) (43342521 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1402, right1402]
  decide +kernel

private theorem cell1236800 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((43342521 / 20000 : ℚ) : ℝ) ((216988633 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1236800 20 (1112115101 / 1000000) (556057551 / 500000) (1402803793 / 100000000)
      (701401899 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1236800 (139) := (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1402 191 696 (43342521 / 20000) (216988633 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1402, right1402]
  decide +kernel

private theorem left1403 :
    midRow21.midSum true 1210 193 = 75596573992597301347417886557391500767435202768 := by
  exact ShortRow.mid_forward left1402 (k := 1402) (by decide) (by decide +kernel)

private theorem right1403 :
    midRow21.midSum false 1404 695 = -11444422797404275633800295795824211193016876484 := by
  exact ShortRow.mid_backward (k := 1403) (i := 695) right1402 (by decide +kernel)

private theorem cell1239992 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((216988633 / 100000 : ℚ) : ℝ) ((217264911 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1239992 20 (6959683 / 6250) (1113549281 / 1000000) (701530773 / 50000000)
      (1403061551 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1239992 (70) := (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1403 192 695 (216988633 / 100000) (217264911 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1403, right1403]
  decide +kernel

private theorem cell1243192 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((217264911 / 100000 : ℚ) : ℝ) ((108762481 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1243192 20 (1114985201 / 1000000) (557492601 / 500000) (17541491 / 1250000)
      (280663857 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1243192 (171) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1403 192 695 (217264911 / 100000) (108762481 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1403, right1403]
  decide +kernel

private theorem cell1246207 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((108762481 / 50000 : ℚ) : ℝ) ((13610923 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 1246207 20 (558168209 / 500000) (1116336419 / 1000000) (1403561507 / 100000000)
      (175445189 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1246207 (206) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1403 192 695 (108762481 / 50000) (13610923 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1403, right1403]
  decide +kernel

private theorem cell1249107 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13610923 / 6250 : ℚ) : ℝ) ((218039521 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1249107 20 (223526911 / 200000) (279408639 / 250000) (1403793943 / 100000000)
      (350948487 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1249107 (-31) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1403 192 695 (13610923 / 6250) (218039521 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1403, right1403]
  decide +kernel

/-- The fixed cuts on row 21 cover the closed interval from
2130.11104 to 2180.39521. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1194390 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2130.11104 2180.39521 := by
  have h := cell1194390 hrh
  have h := h.join (cell1198550 hrh)
  have h := h.join (cell1202719 hrh)
  have h := h.join (cell1206743 hrh)
  have h := h.join (cell1210639 hrh)
  have h := h.join (cell1214335 hrh)
  have h := h.join (cell1218204 hrh)
  have h := h.join (cell1222126 hrh)
  have h := h.join (cell1225906 hrh)
  have h := h.join (cell1229611 hrh)
  have h := h.join (cell1233302 hrh)
  have h := h.join (cell1236800 hrh)
  have h := h.join (cell1239992 hrh)
  have h := h.join (cell1243192 hrh)
  have h := h.join (cell1246207 hrh)
  have h := h.join (cell1249107 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
