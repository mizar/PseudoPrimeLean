/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleStationary
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Tangent bounds for the triangular main term -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For an arbitrary trial width kL, the stationary main term is no larger
than the trial value. The tangent estimate for log and a square suffice. -/
private theorem trial_width_le {L t k c : ℝ} (hl : 0 < L) (ht : 0 < t) (hk : 0 < k)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) (hc : 1.711829 - Real.log (3 * k) ≤ c) :
    t ^ 2 / 4 + t ≤ (L / 2 - Real.log L + c) ^ 2 + k * L := by
  have hp := mul_pos (by norm_num only : (0 : ℝ) < 3) hk
  have hq := mul_pos (by norm_num only : (0 : ℝ) < 3) ht
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hl) hq)
  rw [Real.log_div (mul_pos hp hl).ne' hq.ne', Real.log_mul hp.ne' hl.ne'] at h
  have hu : Real.log (3 * k) + Real.log L - Real.log (3 * t) + 1 ≤ 3 * k * L / (3 * t) := by
    linarith only [h]
  have hv := (le_div_iff₀ (by linarith only [ht] : 0 < 3 * t)).mp hu
  linarith only [hv, mul_le_mul_of_nonneg_right hc ht.le, congrArg (fun u : ℝ ↦ u * t) hs,
    sq_nonneg (L / 2 - Real.log L + c - t / 2)]

/-- Once log u - c reaches one, the derivative of the shifted square
decreases. Compare the logarithm of the ratio to its tangent at one. -/
private theorem ratio_decreasing {u v c : ℝ} (hu : 0 < u) (hv : u ≤ v) (hc : 1 ≤ Real.log u - c) :
    2 * (Real.log v - c) / v ≤ 2 * (Real.log u - c) / u := by
  have hp := hu.trans_le hv
  have h := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne'] at h
  have hm := (le_div_iff₀ hu).mp (show Real.log v - Real.log u + 1 ≤ v / u by linarith only [h])
  apply (div_le_div_iff₀ hp hu).mpr
  linarith only [hm, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)]

/-- The mean value theorem puts the slope of the shifted log square
between the two endpoint derivatives. -/
private theorem square_slope {u v c : ℝ} (hu : 0 < u) (hv : u < v) (hc : 1 ≤ Real.log u - c) :
    2 * (Real.log v - c) / v ≤ ((Real.log v - c) ^ 2 - (Real.log u - c) ^ 2) / (v - u) ∧
      ((Real.log v - c) ^ 2 - (Real.log u - c) ^ 2) / (v - u) ≤ 2 * (Real.log u - c) / u := by
  have hd (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y ↦ (Real.log y - c) ^ 2) (2 * (Real.log x - c) / x) x := by
    convert ((Real.hasDerivAt_log hx.ne').sub_const c).pow 2 using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv]
  obtain ⟨x, hx, he⟩ :=
    exists_hasDerivAt_eq_slope (fun y ↦ (Real.log y - c) ^ 2) (fun y ↦ 2 * (Real.log y - c) / y) hv
      (fun y hy ↦ (hd y (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hd y (hu.trans hy.1))
  rw [← he]
  exact
    ⟨ratio_decreasing (hu.trans hx.1) hx.2.le
        (hc.trans (sub_le_sub (Real.log_le_log hu hx.1.le) le_rfl)),
      ratio_decreasing hu hx.1.le hc⟩

/-- The tangent at A bounds the shifted square on either side.
Increasing the anchor ordinate to a certified upper bound Z preserves
the estimate because both the intercept and the slope increase. -/
private theorem square_majorant {L A c Z : ℝ} (hl : 0 < L) (ha : 0 < A) (hc : 1 ≤ Real.log L - c)
    (hd : 1 ≤ Real.log A - c) (hz : Real.log A - c ≤ Z) :
    (Real.log L - c) ^ 2 ≤ Z ^ 2 - 2 * Z + 2 * Z / A * L := by
  have h : (Real.log L - c) ^ 2 ≤ (Real.log A - c) ^ 2 + 2 * (Real.log A - c) / A * (L - A) := by
    rcases lt_trichotomy L A with h | h | h
    · linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp (square_slope hl h hc).1]
    · rw [h, sub_self, mul_zero, add_zero]
    · linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp (square_slope ha h hd).2]
  have hi :=
    mul_le_mul_of_nonneg_right hz (show 0 ≤ Z + (Real.log A - c) - 2 by linarith only [hd, hz])
  have hm :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz two_pos.le) ha.le) hl.le
  rw [mul_sub, div_mul_cancel₀ _ ha.ne'] at h
  linarith only [hi, hm, h]

/-- All anchors lie above 13, where log is already larger than two. -/
private theorem shifted_log_one {u c : ℝ} (hu : 13 ≤ u) (hc : c ≤ 1) : 1 ≤ Real.log u - c := by
  have h : 2 ≤ Real.log u := by
    apply (Real.le_log_iff_exp_le (by linarith only [hu])).mpr
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at he
    linarith only [he, hu]
  linarith only [h, hc]

/-- For coefficient b the gap after multiplication by 8π is bounded by a single affine
function of L. Choose a trial width kL before applying the tangent at A. -/
theorem triangle_gap_majorant (b : ℝ) {L t k c A Z : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) (hk : 0 < k)
    (hc : 1.711829 - Real.log (3 * k) ≤ c) (hu : c ≤ 1) (ha : 13 ≤ A) (hz : Real.log A - c ≤ Z) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + b) ≤
      (4 * (k + c) - b + 8 * Z / A) * L + 4 * (Z ^ 2 - 2 * Z + 1.114441474759) := by
  have hp : 0 < L := by linarith only [hl]
  have h := trial_width_le hp (by linarith only [ht] : 0 < t) hk hs hc
  have he :=
    square_majorant hp (by linarith only [ha] : 0 < A) (shifted_log_one hl hu)
      (shifted_log_one ha hu) hz
  simp only [div_eq_mul_inv] at h he ⊢
  linarith only [h, he]

/-- The gap after multiplication by 8π is bounded by a single affine
function of L. Choose a trial width kL before applying the tangent at A. -/
private theorem gap_majorant {L t k c A Z : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) (hk : 0 < k)
    (hc : 1.711829 - Real.log (3 * k) ≤ c) (hu : c ≤ 1) (ha : 13 ≤ A) (hz : Real.log A - c ≤ Z) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.649) ≤
      (4 * (k + c) - 6.649 + 8 * Z / A) * L + 4 * (Z ^ 2 - 2 * Z + 1.114441474759) := by
  have hp : 0 < L := by linarith only [hl]
  have h := trial_width_le hp (by linarith only [ht] : 0 < t) hk hs hc
  have he :=
    square_majorant hp (by linarith only [ha] : 0 < A) (shifted_log_one hl hu)
      (shifted_log_one ha hu) hz
  simp only [div_eq_mul_inv] at h he ⊢
  linarith only [h, he]

/-- A common trial width for the two finite ranges. The Taylor
certificate is for log(2.856), rounded down. -/
private theorem trial_low : 1.711829 - Real.log (3 * 0.952) ≤ 0.66241 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 2856 / 1000) (j := 2) (n := 20) (lo :=
      1049419 / 1000000) (hi := 2) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  rw [show (3 : ℝ) * 0.952 = 2856 / 1000 by norm_num only]
  linarith only [h.1]

/-- Below log height 20 the increasing tangent at 20 costs at most 23
after scaling by 8π. -/
theorem triangle_gap_low {L t : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) (hu : L ≤ 20) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.649) ≤ 23 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 20) (j := 4) (n := 18) (lo := 2) (hi :=
      29957323 / 10000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  apply
    (gap_majorant hl ht hs (by norm_num only) trial_low (by norm_num only)
        (by norm_num only : (13 : ℝ) ≤ 20)
        (show Real.log 20 - 0.66241 ≤ 2.3333223 by linarith only [h.2])).trans
  linarith only [hu]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
