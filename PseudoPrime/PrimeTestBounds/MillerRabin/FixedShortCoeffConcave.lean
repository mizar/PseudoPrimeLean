/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCutoff

/-! # Concavity of the corrected coefficient at middle heights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem coeff_log_lower {x : ℝ} (hx : 100 ≤ x) : 2 ≤ Real.log (1 + x / (5569 / 1000)) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 10 3 12 2 3 = true by decide +kernel)).1
  simp only [Rat.cast_ofNat] at h
  exact
    h.trans
      (Real.log_le_log (by norm_num only)
        (by
          rw [div_div_eq_mul_div]
          linarith only [hx]))

private theorem coeff_log_diff {x y : ℝ} (hx : 100 ≤ x) (hxy : x ≤ y) :
    Real.log (1 + y / (5569 / 1000)) - Real.log (1 + x / (5569 / 1000)) ≤ (y - x) / x := by
  have hp : 0 < x := by linarith only [hx]
  have ha : 0 < 1 + x / (5569 / 1000) := by
    rw [div_div_eq_mul_div]
    linarith only [hx]
  have hb : 0 < 1 + y / (5569 / 1000) := by
    rw [div_div_eq_mul_div]
    linarith only [hx, hxy]
  rw [← Real.log_div hb.ne' ha.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans ?_
  rw [sub_le_iff_le_add, sub_div, div_self hp.ne', sub_add_cancel]
  apply (div_le_div_iff₀ ha hp).mpr
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  linarith only [hxy]

private theorem coeff_deriv {x : ℝ} (hx : 100 ≤ x) :
    HasDerivAt fixedShortCoeff
      (2.888 * ((Real.log (1 + x / (5569 / 1000)) - x / ((5569 / 1000) + x)) / x ^ 2)) x := by
  have hp : 0 < x := by linarith only [hx]
  have ha : 0 < 1 + x / (5569 / 1000) := by
    rw [div_div_eq_mul_div]
    linarith only [hx]
  have h := (((hasDerivAt_id' x).div_const ((5569 / 1000) : ℝ)).const_add 1).log ha.ne'
  have he : 1 / (5569 / 1000) / (1 + x / (5569 / 1000)) = 1 / ((5569 / 1000) + x) := by
    rw [div_div]
    ring
  rw [he] at h
  have hd := ((h.div (hasDerivAt_id' x) hp.ne').const_mul (2.888 : ℝ)).const_sub 0.2713
  unfold fixedShortCoeff
  rw [show (5.569 : ℝ) = 5569 / 1000 by norm_num only]
  convert hd using 1
  · funext t
    rw [Pi.div_apply]
    ring
  · ring

private theorem coeff_decreasing {x y : ℝ} (hx : 100 ≤ x) (hxy : x ≤ y) :
    deriv fixedShortCoeff y ≤ deriv fixedShortCoeff x := by
  have hp : 0 < x := by linarith only [hx]
  have hq := hp.trans_le hxy
  have hx' : 0 < (5569 : ℝ) / 1000 + x := by linarith only [hp]
  have hy' : 0 < (5569 : ℝ) / 1000 + y := by linarith only [hq]
  have ha :=
    (div_le_div_iff₀ hx' hy').mpr
      (by linarith only [hxy] : x * (5569 / 1000 + y) ≤ y * (5569 / 1000 + x))
  have hb := (div_le_one hx').mpr (by linarith only : x ≤ 5569 / 1000 + x)
  have hc :=
    (le_sub_iff_add_le.mpr ((add_le_add_right hb 1).trans (by linarith only [coeff_log_lower hx])) :
      1 ≤ Real.log (1 + x / (5569 / 1000)) - x / (5569 / 1000 + x))
  rw [(coeff_deriv (hx.trans hxy)).deriv, (coeff_deriv hx).deriv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num only)
  apply (div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hp)).mpr
  have hd := (le_div_iff₀ hp).mp (coeff_log_diff hx hxy)
  have he := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hxy 2))
  linarith only [he, mul_le_mul_of_nonneg_right hd hp.le,
    mul_le_mul_of_nonneg_right ha (sq_nonneg x), mul_nonneg hq.le (sub_nonneg.mpr hxy)]

/-- For heights at least 100 the corrected coefficient is concave.
The logarithm estimate bounds the change of its derivative. This
allows interpolation between certified endpoint cutoffs. -/
theorem fixedShortCoeff_concave : ConcaveOn ℝ (Set.Ici 100) fixedShortCoeff := by
  have hd : DifferentiableOn ℝ fixedShortCoeff (Set.Ici 100) := fun _ h ↦
    (coeff_deriv h).differentiableAt.differentiableWithinAt
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) hd.continuousOn (hd.mono interior_subset)
  exact fun _ hx _ _ hxy ↦ coeff_decreasing (interior_subset hx) hxy

end PseudoPrime.PrimeTestBounds.MillerRabin
