/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Fixed cuts from 1072678 to 1116260 on row 20 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1388 :
    midRow20.midSum true 1210 178 = 67189490238458547915945420649255494857244256144 := by
  decide +kernel

private theorem right1388 :
    midRow20.midSum false 1389 710 = -11518641271413182175406926492621395938422135052 := by
  decide +kernel

private theorem cell1072678 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((202005951 / 100000 : ℚ) : ℝ) ((4044893 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1072678 20 (517850847 / 500000) (207140339 / 200000) (694283443 / 50000000)
      (1388566891 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1072678 (493) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1388 177 710 (202005951 / 100000) (4044893 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1388, right1388]
  decide +kernel

private theorem cell1075248 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4044893 / 2000 : ℚ) : ℝ) ((40499401 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1075248 20 (129617707 / 125000) (1036941657 / 1000000) (1388806187 / 100000000)
      (86800387 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1075248 (386) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1388 177 710 (4044893 / 2000) (40499401 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1388, right1388]
  decide +kernel

private theorem left1389 :
    midRow20.midSum true 1210 179 = 67567318942916409977608004043108245409335082100 := by
  exact ShortRow.mid_forward left1388 (k := 1388) (by decide) (by decide +kernel)

private theorem right1389 :
    midRow20.midSum false 1390 709 = -11392683593019176030389543022203243663529096952 := by
  exact ShortRow.mid_backward (k := 1389) (i := 709) right1388 (by decide +kernel)

private theorem cell1077969 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40499401 / 20000 : ℚ) : ℝ) ((40549459 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1077969 20 (1038252859 / 1000000) (51912643 / 50000) (55562357 / 4000000)
      (138905893 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1077969 (437) := (fixedShort_ticks_03 psiTick_after_02).2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1389 178 709 (40499401 / 20000) (40549459 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1389, right1389]
  decide +kernel

private theorem cell1080671 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40549459 / 20000 : ℚ) : ℝ) ((101505789 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1080671 20 (1039553269 / 1000000) (103955327 / 100000) (347327317 / 25000000)
      (1389309273 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1080671 (317) := (fixedShort_ticks_03 psiTick_after_02).2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1389 178 709 (40549459 / 20000) (101505789 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1389, right1389]
  decide +kernel

private theorem cell1083528 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((101505789 / 50000 : ℚ) : ℝ) ((203282211 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1083528 20 (104092651 / 100000) (1040926511 / 1000000) (347393323 / 25000000)
      (1389573297 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1083528 (271) := (fixedShort_ticks_03 psiTick_after_02).2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1389 178 709 (101505789 / 50000) (203282211 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1389, right1389]
  decide +kernel

private theorem cell1086457 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((203282211 / 100000 : ℚ) : ℝ) ((101774011 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1086457 20 (3257289 / 3125) (1042332481 / 1000000) (86865203 / 6250000)
      (1389843253 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1086457 (334) := (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1389 178 709 (203282211 / 100000) (101774011 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1389, right1389]
  decide +kernel

private theorem left1390 :
    midRow20.midSum true 1210 180 = 67943786798698116922697549796682077510900092980 := by
  exact ShortRow.mid_forward left1389 (k := 1389) (by decide) (by decide +kernel)

private theorem right1390 :
    midRow20.midSum false 1391 708 = -11267179522910906198565430228410802528766422196 := by
  exact ShortRow.mid_backward (k := 1390) (i := 708) right1389 (by decide +kernel)

private theorem cell1089338 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((101774011 / 50000 : ℚ) : ℝ) ((203805111 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1089338 20 (521856781 / 500000) (1043713563 / 1000000) (1390108071 / 100000000)
      (347527019 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1089338 (431) := (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1390 179 708 (101774011 / 50000) (203805111 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1390, right1390]
  decide +kernel

private theorem cell1092128 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((203805111 / 100000 : ℚ) : ℝ) ((12754001 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 1092128 20 (1045049281 / 1000000) (522524641 / 500000) (695181931 / 50000000)
      (1390363867 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1092128 (413) := (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1390 179 708 (203805111 / 100000) (12754001 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1390, right1390]
  decide +kernel

private theorem cell1094941 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12754001 / 6250 : ℚ) : ℝ) ((10217271 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1094941 20 (209278857 / 200000) (523197143 / 500000) (1390621101 / 100000000)
      (695310553 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1094941 (173) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1390 179 708 (12754001 / 6250) (10217271 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1390, right1390]
  decide +kernel

private theorem cell1098003 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10217271 / 5000 : ℚ) : ℝ) ((20462167 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1098003 20 (1047856383 / 1000000) (16372756 / 15625) (1390900361 / 100000000)
      (695450183 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1098003 (214) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1390 179 708 (10217271 / 5000) (20462167 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1390, right1390]
  decide +kernel

private theorem left1391 :
    midRow20.midSum true 1210 181 = 68318875404192723518865305911158877161112542712 := by
  exact ShortRow.mid_forward left1390 (k := 1390) (by decide) (by decide +kernel)

private theorem right1391 :
    midRow20.midSum false 1392 707 = -11142136892159356270963115193410117888069560300 := by
  exact ShortRow.mid_backward (k := 1391) (i := 707) right1390 (by decide +kernel)

private theorem cell1101013 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20462167 / 10000 : ℚ) : ℝ) ((102444293 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1101013 20 (209858333 / 200000) (524645833 / 500000) (34779353 / 2500000)
      (11129393 / 800000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1101013 (292) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1391 180 707 (20462167 / 10000) (102444293 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1391, right1391]
  decide +kernel

private theorem cell1103925 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((102444293 / 50000 : ℚ) : ℝ) ((41031549 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1103925 20 (65667397 / 62500) (1050678353 / 1000000) (695719127 / 50000000)
      (1391438259 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1103925 (243) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1391 180 707 (102444293 / 50000) (41031549 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1391, right1391]
  decide +kernel

private theorem cell1106866 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((41031549 / 20000 : ℚ) : ℝ) ((102718359 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1106866 20 (1052076993 / 1000000) (526038497 / 500000) (1391704313 / 100000000)
      (695852159 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1106866 (108) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1391 180 707 (41031549 / 20000) (102718359 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1391, right1391]
  decide +kernel

private theorem cell1109917 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((102718359 / 50000 : ℚ) : ℝ) ((102860147 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1109917 20 (32922687 / 31250) (210705197 / 200000) (1391979577 / 100000000)
      (695989791 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1109917 (18) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1391 180 707 (102718359 / 50000) (102860147 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1391, right1391]
  decide +kernel

private theorem left1392 :
    midRow20.midSum true 1210 182 = 68692556430901751172716196799683090629763594236 := by
  exact ShortRow.mid_forward left1391 (k := 1391) (by decide) (by decide +kernel)

private theorem right1392 :
    midRow20.midSum false 1393 706 = -11017563479756689792175462236809455801658446092 := by
  exact ShortRow.mid_backward (k := 1392) (i := 706) right1391 (by decide +kernel)

private theorem cell1113024 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((102860147 / 50000 : ℚ) : ℝ) ((206015253 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1113024 20 (527499763 / 500000) (1054999527 / 1000000) (1392259117 / 100000000)
      (696129561 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1113024 (-151) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1392 181 706 (102860147 / 50000) (206015253 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1392, right1392]
  decide +kernel

private theorem cell1116260 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((206015253 / 100000 : ℚ) : ℝ) ((206295421 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1116260 20 (528266031 / 500000) (1056532063 / 1000000) (696274717 / 50000000)
      (1392549439 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1116260 (-53) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1392 181 706 (206015253 / 100000) (206295421 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1392, right1392]
  decide +kernel

/-- The fixed cuts on row 20 cover the closed interval from
2020.05951 to 2062.95421. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1072678 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2020.05951 2062.95421 := by
  have h := cell1072678 hrh
  have h := h.join (cell1075248 hrh)
  have h := h.join (cell1077969 hrh)
  have h := h.join (cell1080671 hrh)
  have h := h.join (cell1083528 hrh)
  have h := h.join (cell1086457 hrh)
  have h := h.join (cell1089338 hrh)
  have h := h.join (cell1092128 hrh)
  have h := h.join (cell1094941 hrh)
  have h := h.join (cell1098003 hrh)
  have h := h.join (cell1101013 hrh)
  have h := h.join (cell1103925 hrh)
  have h := h.join (cell1106866 hrh)
  have h := h.join (cell1109917 hrh)
  have h := h.join (cell1113024 hrh)
  have h := h.join (cell1116260 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
