/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # Rational margins for the asymptotic seed parameters -/

public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Entropy of retaining a fraction `r` of the initial primorial factors. -/
noncomputable def seedEntropy (r : ℝ) : ℝ :=
  -(r * Real.log r + (1 - r) * Real.log (1 - r))

/-- The entropy at one third equals the normalized coefficient of the
weighted binomial lower bound. -/
theorem seedEntropy_third : seedEntropy (1 / 3) = Real.log (27 / 4) / 3 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num only]
  rw [Real.log_div (by norm_num only : (1 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (2 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow, Real.log_one]
  push_cast
  ring

/-- Certified rational entropy lower bound for the one-third construction. -/
theorem seedEntropy_third_lower : (1273 / 2000 : ℝ) < seedEntropy (1 / 3) := by
  rw [seedEntropy_third, Real.log_div (by norm_num only : (27 : ℝ) ≠ 0) (by norm_num only),
    show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num only, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num only,
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- Express the three-eighths entropy by the three logarithms in the
weighted binomial expansion. -/
theorem seedEntropy_three_eighths_eq :
    seedEntropy (3 / 8) = 3 * Real.log 2 - (3 / 8) * Real.log 3 - (5 / 8) * Real.log 5 := by
  unfold seedEntropy
  rw [show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num only,
    Real.log_div (by norm_num only : (3 : ℝ) ≠ 0) (by norm_num only),
    Real.log_div (by norm_num only : (5 : ℝ) ≠ 0) (by norm_num only),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num only, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only

/-- Certified rational entropy lower bound for the three-eighths construction. -/
theorem seedEntropy_three_eighths : (1323 / 2000 : ℝ) < seedEntropy (3 / 8) := by
  rw [seedEntropy_three_eighths_eq]
  linarith only [Real.log_three_lt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9]

/-- Rational comparison for the baseline unconditional coefficient `2.36`. -/
theorem seed_coefficient_236 :
    (1 : ℝ) + (1 - 2 / 5) * ((1 / 3) / (2 / 5) + 1 / 100000) <
      (59 / 25) * (999 / 1000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.31` with distribution exponent `83/200`. -/
theorem seed_coefficient_231 :
    (1 : ℝ) + (1 - 83 / 200) * ((1 / 3) / (83 / 200) + 1 / 100000) <
      (231 / 100) * (9999 / 10000) * seedEntropy (1 / 3) := by
  linarith only [seedEntropy_third_lower]

/-- Rational comparison for coefficient `2.08` at the distribution exponent
used in the GRH branch. This arithmetic comparison has no analytic hypothesis. -/
theorem seed_coefficient_208 :
    (1 : ℝ) + (1 - 4999 / 10000) * ((3 / 8) / (4999 / 10000) + 1 / 100000) <
      (52 / 25) * (99999 / 100000) * seedEntropy (3 / 8) := by
  linarith only [seedEntropy_three_eighths]

private theorem weighted_log_ratio_le {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    r * (Real.log p - Real.log r) ≤ p - r := by
  rw [← Real.log_div hp.ne' hr.ne']
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hp hr)) hr.le
  rw [sub_mul, div_mul_cancel₀ _ hr.ne', one_mul, mul_comm] at h
  exact h

/-- On the open unit interval the seed entropy lies below its tangent at p.
This gives the sharp coefficient when the affine numerator matches the tangent. -/
theorem seedEntropy_le_crossEntropy {r p : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : 0 < p) (hp' : p < 1) :
    seedEntropy r ≤ -(r * Real.log p + (1 - r) * Real.log (1 - p)) := by
  unfold seedEntropy
  linarith only [weighted_log_ratio_le hr hp,
    weighted_log_ratio_le (sub_pos.mpr hr') (sub_pos.mpr hp')]

/-- The minimum GRH entropy coefficient is the reciprocal logarithm of the golden ratio,
attained when the retained fraction is the reciprocal of its square. -/
theorem grh_entropy_coefficient_min :
    IsLeast ((fun r : ℝ => (1 + r) / seedEntropy r) '' Set.Ioo 0 (1 / 2))
      (1 / Real.log Real.goldenRatio) := by
  let φ := Real.goldenRatio
  let p := (φ ^ 2)⁻¹
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hφ₀ := zero_lt_one.trans hφ
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hp : 0 < p := inv_pos.mpr (sq_pos_of_pos hφ₀)
  have hhalf : p < 1 / 2 := by
    rw [show p = 1 / φ ^ 2 by rw [one_div]]
    exact one_div_lt_one_div_of_lt (by norm_num only) (by linarith only [hφ, hsq])
  have hcomp : 1 - p = φ⁻¹ := by
    change 1 - (φ ^ 2)⁻¹ = φ⁻¹
    apply (mul_left_inj' (sq_pos_of_pos hφ₀).ne').mp
    rw [sub_mul, one_mul, inv_mul_cancel₀ (sq_pos_of_pos hφ₀).ne', pow_two, ← mul_assoc,
      inv_mul_cancel₀ hφ₀.ne', one_mul]
    nlinarith only [hsq]
  have he (r : ℝ) : -(r * Real.log p + (1 - r) * Real.log (1 - p)) =
      (1 + r) * Real.log φ := by
    simp only [hcomp, p, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    ring
  have hl := Real.log_pos hφ
  refine ⟨⟨p, ⟨hp, hhalf⟩, ?_⟩, ?_⟩
  · have hEnt : seedEntropy p = (1 + p) * Real.log φ := he p
    change (1 + p) / seedEntropy p = 1 / Real.log φ
    rw [hEnt, ← div_div, div_self (by linarith only [hp] : 1 + p ≠ 0)]
  · rintro _ ⟨r, ⟨hr, hrh⟩, rfl⟩
    have hr' : r < 1 := by linarith only [hrh]
    have hent : 0 < seedEntropy r := by
      unfold seedEntropy
      exact neg_pos.mpr (add_neg (mul_neg_of_pos_of_neg hr (Real.log_neg hr hr'))
        (mul_neg_of_pos_of_neg (sub_pos.mpr hr')
          (Real.log_neg (sub_pos.mpr hr') (by linarith only [hr]))))
    apply (div_le_div_iff₀ hl hent).mpr
    rw [one_mul]
    exact (seedEntropy_le_crossEntropy hr hr' hp (by linarith only [hhalf])).trans_eq (he r)

/-- The infimum over the admissible retained fractions equals the attained GRH coefficient. -/
theorem grh_entropy_coefficient_inf :
    sInf ((fun r : ℝ => (1 + r) / seedEntropy r) '' Set.Ioo 0 (1 / 2)) =
      1 / Real.log Real.goldenRatio := by
  exact grh_entropy_coefficient_min.csInf_eq

end PseudoPrime.AnalyticNumberTheory.AGP
