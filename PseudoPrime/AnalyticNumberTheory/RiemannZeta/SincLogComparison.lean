/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiScale
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegralMain194
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Comparison of the sinc main term with the logarithmic bounds -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Logarithmic comparison function at log height L, with constant b.
Use b = 8.1 for psi and b = 9.25 for theta. -/
@[expose]
noncomputable def sincLogBound (b L : ℝ) : ℝ :=
  L * (L - 4 * Real.log L + b) / (8 * Real.pi)

/-- The shift in the completed square for the main-term difference.
It includes the logarithm of the reciprocal smoothing factor 4/3. -/
private noncomputable def logShift : ℝ :=
  748 / 1000 + Real.log (4 / 3)

/-- Complete the square in the logarithmic remainder. Multiplication by
8π removes both denominators before the comparison at the lower endpoint. -/
private theorem main_gap_eq {L : ℝ} (hp : 0 < L) (b : ℝ) :
    (sincMain L - sincLogBound b L) * (8 * Real.pi) =
      (4 * (logShift + 3 / 4) - b) * L + 4 * ((Real.log L - logShift) ^ 2 + 900496 / 1000000) := by
  have he : Real.log (3 * L / 4) = Real.log L - Real.log (4 / 3) := by
    rw [← Real.log_div hp.ne' (by norm_num only)]
    congr 1
    ring
  unfold sincMain sincLogBound sincQuadratic sincArgument logShift
  rw [he, sub_mul, div_mul_cancel₀ _ (mul_pos (by norm_num only) Real.pi_pos).ne',
    show (8 : ℝ) * Real.pi = 2 * Real.pi * 4 by ring, ← mul_assoc,
    div_mul_cancel₀ _ (mul_pos zero_lt_two Real.pi_pos).ne']
  ring

/-- For r ≥ 0, the cubic tangent to the exponential at r/3 gives
1 + r + r²/3 ≤ exp r. The omitted cubic term is nonnegative. -/
private theorem exp_cubic_lower {r : ℝ} (hr : 0 ≤ r) : 1 + r + r ^ 2 / 3 ≤ Real.exp r := by
  have h := pow_le_pow_left₀ (by linarith only [hr] : 0 ≤ r / 3 + 1) (Real.add_one_le_exp (r / 3)) 3
  rw [← Real.exp_natCast_mul,
    show ((3 : ℕ) : ℝ) * (r / 3) = r by
      norm_num only [Nat.cast_ofNat]; ring] at h
  linarith only [h, pow_nonneg hr 3]

/-- From a base height A with log A minus the shift at least 3/2, the
increase of the square is bounded by its tangent in the height variable. -/
private theorem log_square_tangent {A L : ℝ} (ha : 0 < A) (hl : A ≤ L)
    (hz : 3 / 2 ≤ Real.log A - logShift) :
    (Real.log L - logShift) ^ 2 - (Real.log A - logShift) ^ 2 ≤
      2 * (Real.log A - logShift) * ((L - A) / A) := by
  let r := Real.log L - Real.log A
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.log_le_log ha hl)
  have he := exp_cubic_lower hr
  have h : Real.exp r = (L - A) / A + 1 := by
    dsimp only [r]
    rw [Real.exp_sub, Real.exp_log (ha.trans_le hl), Real.exp_log ha, sub_div, div_self ha.ne']
    ring
  rw [h] at he
  have hm := mul_le_mul_of_nonneg_left he (by linarith only [hz] : 0 ≤ Real.log A - logShift)
  have hs := mul_le_mul_of_nonneg_right hz (sq_nonneg r)
  dsimp only [r] at hm hs
  linarith only [hm, hs]

/-- A nonpositive tangent slope at A bounds the scaled difference on
the full half-line. The test is linear in the shift and log A. -/
private theorem main_gap_le {A L b : ℝ} (ha : 0 < A) (hl : A ≤ L)
    (hz : 3 / 2 ≤ Real.log A - logShift)
    (hs : (4 * (logShift + 3 / 4) - b) * A + 8 * (Real.log A - logShift) ≤ 0) :
    (sincMain L - sincLogBound b L) * (8 * Real.pi) ≤
      (4 * (logShift + 3 / 4) - b) * A + 4 * ((Real.log A - logShift) ^ 2 + 900496 / 1000000) := by
  rw [main_gap_eq (ha.trans_le hl)]
  have h := log_square_tangent ha hl hz
  rw [← mul_div_assoc, le_div_iff₀ ha] at h
  apply (mul_le_mul_iff_left₀ ha).mp
  linarith only [h, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hl)]

/-- Five decimal places for the fixed shift suffice for every comparison.
Use rational Taylor enclosures for log(4/3). -/
private theorem shift_range : 103568 / 100000 ≤ logShift ∧ logShift ≤ 103569 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck (4 / 3) 0 16 (28768 / 100000) (28769 / 100000) = true
        from by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  unfold logShift
  constructor <;> linarith only [h.1, h.2]

/-- Enclose log(13815 / 1000) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_13815 :
    262575 / 100000 ≤ Real.log (13815 / 1000) ∧ Real.log (13815 / 1000) ≤ 262576 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (13815 / 1000) 4 18 (262575 / 100000) (262576 / 100000) =
          true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(15) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_15 : 270805 / 100000 ≤ Real.log (15) ∧ Real.log (15) ≤ 270806 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck (15) 4 18 (270805 / 100000) (270806 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(157 / 10) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_157 :
    275366 / 100000 ≤ Real.log (157 / 10) ∧ Real.log (157 / 10) ≤ 275367 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (157 / 10) 4 18 (275366 / 100000) (275367 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(18) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_18 : 289037 / 100000 ≤ Real.log (18) ∧ Real.log (18) ≤ 289038 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck (18) 4 18 (289037 / 100000) (289038 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(22) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_22 : 309104 / 100000 ≤ Real.log (22) ∧ Real.log (22) ≤ 309105 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck (22) 4 18 (309104 / 100000) (309105 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(89 / 4) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_2225 :
    310234 / 100000 ≤ Real.log (89 / 4) ∧ Real.log (89 / 4) ≤ 310235 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (89 / 4) 4 18 (310234 / 100000) (310235 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Enclose log(45 / 2) by the rational series around the power of two 16.
The two endpoints are used in the half-line comparisons. -/
private theorem log_at_225 :
    311351 / 100000 ≤ Real.log (45 / 2) ∧ Real.log (45 / 2) ≤ 311352 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (45 / 2) 4 18 (311351 / 100000) (311352 / 100000) = true
        from by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- From 13815 / 1000 onward the sinc main term exceeds the bound with b = 81 / 10
by at most 20 / 1000. Check the slope and the square at the left endpoint. -/
theorem sinc_gap_13815 {L : ℝ} (hl : 13815 / 1000 ≤ L) :
    sincMain L - sincLogBound (81 / 10) L ≤ 20 / 1000 := by
  have hz : 3 / 2 ≤ Real.log (13815 / 1000) - logShift := by
    linarith only [log_at_13815.1, shift_range.2]
  have hs :=
    main_gap_le (b := 81 / 10) (by norm_num only) hl hz
      (by linarith only [log_at_13815.2, shift_range.1, shift_range.2])
  have hq :=
    pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log (13815 / 1000) - logShift)
      (by linarith only [log_at_13815.2, shift_range.1] :
        Real.log (13815 / 1000) - logShift ≤ 159008 / 100000)
      2
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  linarith only [hs, hq, shift_range.2, Real.pi_gt_d4]

/-- From 18 onward the sinc main term exceeds the bound with b = 81 / 10
by at most 6 / 1000. Check the slope and the square at the left endpoint. -/
theorem sinc_gap_18 {L : ℝ} (hl : 18 ≤ L) : sincMain L - sincLogBound (81 / 10) L ≤ 6 / 1000 := by
  have hz : 3 / 2 ≤ Real.log (18) - logShift := by linarith only [log_at_18.1, shift_range.2]
  have hs :=
    main_gap_le (b := 81 / 10) (by norm_num only) hl hz
      (by linarith only [log_at_18.2, shift_range.1, shift_range.2])
  have hq :=
    pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log (18) - logShift)
      (by linarith only [log_at_18.2, shift_range.1] : Real.log (18) - logShift ≤ 185470 / 100000) 2
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  linarith only [hs, hq, shift_range.2, Real.pi_gt_d4]

/-- From 22 onward the sinc main term exceeds the bound with b = 37 / 4
by at most -1028 / 1000. Check the slope and the square at the left endpoint. -/
theorem sinc_gap_22 {L : ℝ} (hl : 22 ≤ L) :
    sincMain L - sincLogBound (37 / 4) L ≤ -1028 / 1000 := by
  have hz : 3 / 2 ≤ Real.log (22) - logShift := by linarith only [log_at_22.1, shift_range.2]
  have hs :=
    main_gap_le (b := 37 / 4) (by norm_num only) hl hz
      (by linarith only [log_at_22.2, shift_range.1, shift_range.2])
  have hq :=
    pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log (22) - logShift)
      (by linarith only [log_at_22.2, shift_range.1] : Real.log (22) - logShift ≤ 205537 / 100000) 2
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  linarith only [hs, hq, shift_range.2, Real.pi_lt_d4]

/-- The difference between the Lee–Nosal coefficient and the bound
with b = 8.1 increases from any positive A with log A ≥ 2. Use the
lower logarithmic tangent at A and clear the factor L. -/
private theorem lee_gap_mono {A L : ℝ} (ha : 0 < A) (hl : A ≤ L) (hz : 2 ≤ Real.log A) :
    A * (3 * Real.log A - 81 / 10) / (8 * Real.pi) ≤
      leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  have hp := ha.trans_le hl
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hp ha)
  rw [inv_div, Real.log_div hp.ne' ha.ne'] at h
  have ht := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, div_mul_cancel₀ _ hp.ne'] at ht
  unfold leeNosalPsiLog sincLogBound
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num only) Real.pi_pos).le
  linarith only [ht, mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hl), hl]

/-- From log height 13815 / 1000 the gap between the two comparison functions
is at least -124 / 1000. Substitute the lower log enclosure at the base. -/
theorem lee_gap_13815 {L : ℝ} (hl : 13815 / 1000 ≤ L) :
    -124 / 1000 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_13815.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_13815.1, Real.pi_gt_d4]

/-- From log height 15 the gap between the two comparison functions
is at least 0. Substitute the lower log enclosure at the base. -/
theorem lee_gap_15 {L : ℝ} (hl : 15 ≤ L) : 0 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_15.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_15.1]

/-- From log height 157 / 10 the gap between the two comparison functions
is at least 100 / 1000. Substitute the lower log enclosure at the base. -/
theorem lee_gap_157 {L : ℝ} (hl : 157 / 10 ≤ L) :
    100 / 1000 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_157.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_157.1, Real.pi_lt_d4]

/-- From log height 22 the gap between the two comparison functions
is at least 1026 / 1000. Substitute the lower log enclosure at the base. -/
theorem lee_gap_22 {L : ℝ} (hl : 22 ≤ L) :
    1026 / 1000 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_22.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_22.1, Real.pi_lt_d4]

/-- From log height 89 / 4 the gap between the two comparison functions
is at least 1068 / 1000. Substitute the lower log enclosure at the base. -/
theorem lee_gap_2225 {L : ℝ} (hl : 89 / 4 ≤ L) :
    1068 / 1000 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_2225.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_2225.1, Real.pi_lt_d4]

/-- From log height 45 / 2 the gap between the two comparison functions
is at least 1110 / 1000. Substitute the lower log enclosure at the base. -/
theorem lee_gap_225 {L : ℝ} (hl : 45 / 2 ≤ L) :
    1110 / 1000 ≤ leeNosalPsiLog L - sincLogBound (81 / 10) L := by
  apply le_trans _ (lee_gap_mono (by norm_num only) hl (by linarith only [log_at_225.1]))
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [log_at_225.1, Real.pi_lt_d4]

/-- Up through a million the Lee–Nosal coefficient is no larger than
the comparison function with b = 8.1. Bound log log x by log 14. -/
theorem lee_le_sinc_million {x : ℝ} (ha : 101 ≤ x) (hb : x ≤ 1000000) :
    leeNosalPsiLog (Real.log x) ≤ sincLogBound (81 / 10) (Real.log x) := by
  have hp := Real.log_pos (by linarith only [ha] : 1 < x)
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 1000000 20 12 0 14 = true from by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_zero] at h
  have ht :=
    (Real.log_le_log hp ((Real.log_le_log (by linarith only [ha]) hb).trans h.2)).trans
      Analysis.log_fourteen_le
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (by linarith only [ht] :
          Real.log x - Real.log (Real.log x) ≤ Real.log x - 4 * Real.log (Real.log x) + 81 / 10)
        hp.le)
      (mul_pos (by norm_num only) Real.pi_pos).le

/-- Bound the scaled gap on a finite interval by the tangent at A.
The slope may be positive, so keep the full interval length D. -/
private theorem sinc_gap_cell {A L D z : ℝ} (ha : 0 < A) (hl : A ≤ L) (hu : L - A ≤ D)
    (hz : 3 / 2 ≤ Real.log A - logShift) (he : Real.log A - logShift ≤ z)
    (hs : 0 ≤ (4 * (1.03569 + 3 / 4) - 7.8) * A + 8 * z)
    (hn :
      ((4 * (1.03569 + 3 / 4) - 7.8) * A + 4 * (z ^ 2 + 0.900496)) * A +
          ((4 * (1.03569 + 3 / 4) - 7.8) * A + 8 * z) * D ≤
        0.255 * (8 * 3.1415) * A) :
    sincMain L - sincLogBound 7.8 L ≤ 0.255 := by
  have ht := log_square_tangent ha hl hz
  rw [← mul_div_assoc, le_div_iff₀ ha] at ht
  have hq := pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log A - logShift) he 2
  have hc : logShift ≤ 1.03569 := by linarith only [shift_range.2]
  have hd := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)
  have hb := mul_le_mul_of_nonneg_left hu hs
  have hg := main_gap_eq (ha.trans_le hl) 7.8
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  apply (mul_le_mul_iff_left₀ ha).mp
  linarith only [ht, hd, hb, hn, mul_le_mul_of_nonneg_right hq ha.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (ha.le.trans hl)) ha.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_d4.le ha.le, congrArg (fun u : ℝ ↦ u * A) hg]

/-- Certified logarithm for the tangent comparison at 26. -/
private theorem log_at_26 : 325809 / 100000 ≤ Real.log 26 ∧ Real.log 26 ≤ 325810 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 26) (j := 5) (n := 18) (lo := 325809 / 100000)
      (hi := 325810 / 100000) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified logarithm for the tangent comparison at 28. -/
private theorem log_at_28 : 333220 / 100000 ≤ Real.log 28 ∧ Real.log 28 ≤ 333221 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 28) (j := 5) (n := 18) (lo := 333220 / 100000)
      (hi := 333221 / 100000) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified logarithm for the tangent comparison at 66. -/
private theorem log_at_66 : 418965 / 100000 ≤ Real.log 66 ∧ Real.log 66 ≤ 418966 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 66) (j := 6) (n := 18) (lo := 418965 / 100000)
      (hi := 418966 / 100000) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The tangent at 28 has nonpositive slope for the coefficient 7.8.
Bound its value by the certified logarithm at the same endpoint. -/
theorem sinc_gap_78_from28 {L : ℝ} (hl : 28 ≤ L) : sincMain L - sincLogBound 7.8 L ≤ 0.255 := by
  have hz : 3 / 2 ≤ Real.log 28 - logShift := by linarith only [log_at_28.1, shift_range.2]
  have hs :=
    main_gap_le (b := 7.8) (by norm_num only) hl hz
      (by linarith only [log_at_28.2, shift_range.1, shift_range.2])
  have hq :=
    pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log 28 - logShift)
      (by linarith only [log_at_28.2, shift_range.1] : Real.log 28 - logShift ≤ 2.29653) 2
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  linarith only [hs, hq, shift_range.2, Real.pi_gt_d4]

/-- The tangent at 66 has nonpositive slope for the coefficient 7.8.
Bound its value by the certified logarithm at the same endpoint. -/
theorem sinc_gap_78_from66 {L : ℝ} (hl : 66 ≤ L) : sincMain L - sincLogBound 7.8 L ≤ 0.001 := by
  have hz : 3 / 2 ≤ Real.log 66 - logShift := by linarith only [log_at_66.1, shift_range.2]
  have hs :=
    main_gap_le (b := 7.8) (by norm_num only) hl hz
      (by linarith only [log_at_66.2, shift_range.1, shift_range.2])
  have hq :=
    pow_le_pow_left₀ (by linarith only [hz] : 0 ≤ Real.log 66 - logShift)
      (by linarith only [log_at_66.2, shift_range.1] : Real.log 66 - logShift ≤ 3.15398) 2
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mp
  linarith only [hs, hq, shift_range.2, Real.pi_gt_d4]

/-- The 7.8 gap stays below 0.255 above log height 18. Three rising
tangents cover the interval before the decreasing tangent at 28. -/
theorem sinc_gap_78 {L : ℝ} (hl : 18 ≤ L) : sincMain L - sincLogBound 7.8 L ≤ 0.255 := by
  rcases le_total L 22 with hu | h22
  · exact
      sinc_gap_cell (D := 4) (z := 1.8547) (by norm_num only) hl (by linarith only [hu])
        (by linarith only [log_at_18.1, shift_range.2])
        (by linarith only [log_at_18.2, shift_range.1]) (by norm_num only) (by norm_num only)
  rcases le_total L 26 with hu | h26
  · exact
      sinc_gap_cell (D := 4) (z := 2.05537) (by norm_num only) h22 (by linarith only [hu])
        (by linarith only [log_at_22.1, shift_range.2])
        (by linarith only [log_at_22.2, shift_range.1]) (by norm_num only) (by norm_num only)
  rcases le_total L 28 with hu | h28
  · exact
      sinc_gap_cell (D := 2) (z := 2.22242) (by norm_num only) h26 (by linarith only [hu])
        (by linarith only [log_at_26.1, shift_range.2])
        (by linarith only [log_at_26.2, shift_range.1]) (by norm_num only) (by norm_num only)
  exact sinc_gap_78_from28 h28

/-- Before log height 18 the original gap estimate plus the linear
cost of lowering 8.1 to 7.8 fits within 0.236. -/
theorem sinc_gap_78_low {L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : L ≤ 18) :
    sincMain L - sincLogBound 7.8 L ≤ 0.236 := by
  have he : sincLogBound (81 / 10) L - sincLogBound 7.8 L ≤ 0.216 := by
    unfold sincLogBound
    rw [← sub_div, div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)]
    linarith only [hu, Real.pi_gt_d4]
  linarith only [he, sinc_gap_13815 hl]

/-- Before 15.7 the smaller linear cost fits within the early 0.22 saving. -/
theorem sinc_gap_78_early {L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : L ≤ 157 / 10) :
    sincMain L - sincLogBound 7.8 L ≤ 0.22 := by
  have he : sincLogBound (81 / 10) L - sincLogBound 7.8 L ≤ 0.2 := by
    unfold sincLogBound
    rw [← sub_div, div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)]
    linarith only [hu, Real.pi_gt_d4]
  linarith only [he, sinc_gap_13815 hl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
