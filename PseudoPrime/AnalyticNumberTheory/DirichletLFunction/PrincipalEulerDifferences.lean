/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PseudoPrime.Analysis.RealAxisDifferenceWeights
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedMangoldtBounds
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaSignedEulerIdentity

/-! # Real-axis differences of the principal Euler logarithmic derivative -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- To the right of one, the real principal logarithmic derivative is the
negative untwisted Mangoldt series. -/
theorem re_principal_logDeriv_eq_tsum {s : ℝ} (hs : 1 < s) :
    (logDeriv (1 : DirichletCharacter ℂ 1).LFunction (s : ℂ)).re =
      -(∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s) := by
  rw [re_logDeriv_eq_signed_Mangoldt_tsum _ hs]
  simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), Complex.one_re, one_mul]

/-- The negative principal logarithmic derivative is nonincreasing to the
right of one by termwise exponent comparison in the Mangoldt series. -/
theorem neg_re_principal_logDeriv_antitone {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    -(logDeriv (1 : DirichletCharacter ℂ 1).LFunction (t : ℂ)).re ≤
      -(logDeriv (1 : DirichletCharacter ℂ 1).LFunction (s : ℂ)).re := by
  rw [re_principal_logDeriv_eq_tsum hs, re_principal_logDeriv_eq_tsum (hs.trans_le hst), neg_neg,
    neg_neg]
  exact Arithmetic.tsum_vonMangoldt_div_rpow_antitone hs hst

/-- The left endpoint supplies the upper secant bound for inverse real powers. -/
private theorem rpow_difference_le_log_weight {a σ τ : ℝ} (ha : 0 < a) :
    1 / a ^ σ - 1 / a ^ τ ≤ (τ - σ) * Real.log a / a ^ σ := by
  have h := neg_le_neg (Analysis.log_weight_le_rpow_difference (σ := τ) (τ := σ) ha)
  simpa only [neg_sub, ← neg_div, ← neg_mul] using h

/-- The logarithm-weighted inverse power is bounded by the inverse power at a
smaller exponent, with explicit loss depending on the exponent gap. -/
private theorem log_weight_rpow_le {a σ s : ℝ} (ha : 1 ≤ a) (hs : s < σ) :
    Real.log a / a ^ σ ≤ (1 / (2 * (σ - s))) * (1 / a ^ s) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have h := Real.mul_exp_neg_le_exp_neg_one ((σ - s) * Real.log a)
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num only) Real.exp_one_gt_two.le
  have hd : 0 < 2 * (σ - s) := mul_pos (by norm_num only) (sub_pos.mpr hs)
  have hp : 0 < a ^ σ := Real.rpow_pos_of_pos ha' _
  have hq : 0 < a ^ s := Real.rpow_pos_of_pos ha' _
  have hr : Real.exp (-((σ - s) * Real.log a)) = a ^ s / a ^ σ := by
    rw [← neg_mul, neg_sub, mul_comm, ← Real.rpow_def_of_pos ha', Real.rpow_sub ha']
  rw [hr] at h
  have hh := h.trans he
  rw [← mul_div_assoc] at hh
  have hbound := (div_le_iff₀ hp).mp hh
  rw [one_div_mul_one_div]
  apply (div_le_div_iff₀ hp (mul_pos hd hq)).mpr
  linarith only [hbound]

/-- A single Mangoldt term changes by at most the secant weight times its
value at the auxiliary exponent. The zero index contributes nothing. -/
private theorem mangoldt_difference_le {s σ τ : ℝ} (hs : s < σ) (hst : σ ≤ τ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ -
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ τ ≤
      ((τ - σ) / (2 * (σ - s))) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, zero_div, sub_zero, mul_zero, le_refl]
  have ha : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le ha
  have h := rpow_difference_le_log_weight (σ := σ) (τ := τ) hp
  have hk := mul_le_mul_of_nonneg_left (log_weight_rpow_le ha hs) (sub_nonneg.mpr hst)
  rw [← mul_div_assoc] at hk
  have hΛ := mul_le_mul_of_nonneg_left (h.trans hk) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
  convert hΛ using 1 <;> ring

/-- For 1<s<σ≤τ, the change of the principal real logarithmic derivative
is bounded by (τ−σ)/(2(σ−s)) times the negative value at s.
Compare the two Mangoldt terms before summing their convergent series. -/
theorem re_principal_logDeriv_sub_le {s σ τ : ℝ} (hs : 1 < s) (hsσ : s < σ) (hστ : σ ≤ τ) :
    (logDeriv (1 : DirichletCharacter ℂ 1).LFunction (τ : ℂ)).re -
        (logDeriv (1 : DirichletCharacter ℂ 1).LFunction (σ : ℂ)).re ≤
      (τ - σ) / (2 * (σ - s)) * -(logDeriv (1 : DirichletCharacter ℂ 1).LFunction (s : ℂ)).re := by
  have hσ := Arithmetic.summable_vonMangoldt_div_rpow (hs.trans hsσ)
  have hτ := Arithmetic.summable_vonMangoldt_div_rpow ((hs.trans hsσ).trans_le hστ)
  have h :=
    (hσ.sub hτ).tsum_le_tsum (mangoldt_difference_le hsσ hστ)
      ((Arithmetic.summable_vonMangoldt_div_rpow hs).mul_left ((τ - σ) / (2 * (σ - s))))
  rw [hσ.tsum_sub hτ, tsum_mul_left] at h
  rw [re_principal_logDeriv_eq_tsum hs, re_principal_logDeriv_eq_tsum (hs.trans hsσ),
    re_principal_logDeriv_eq_tsum ((hs.trans hsσ).trans_le hστ), neg_neg, neg_sub_neg]
  exact h

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
