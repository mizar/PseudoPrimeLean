/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogPowerIntegralBounds
public import PseudoPrime.Analysis.LogDirichletNumericalBounds
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # Explicit real bounds for the von Mangoldt Dirichlet series

The logarithmic-power integral comparison gives a bound using only the real part's
distance from one. No prime number theorem or Riemann hypothesis is needed.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For any real exponent and natural n, the von Mangoldt term divided by n^sigma
is bounded by (log n+1)n^(-sigma). Use von Mangoldt at most log n and the
nonnegative reciprocal power. This is the termwise input for the integral comparison. -/
theorem vonMangoldt_div_rpow_le_envelope {σ : ℝ} (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ ≤ (Real.log n + 1) * (n : ℝ) ^ (-σ) := by
  have hn :=
    div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log (n := n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact
    hn.trans
      (by
        rw [div_eq_mul_inv]
        exact
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)))

/-- For sigma greater than one, the real von Mangoldt Dirichlet series is summable.
Dominate its nonnegative terms by the summable logarithmic-power envelope.
This justifies infinite-sum comparisons and removal of the zero terms at zero and one. -/
theorem summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have hr : 0 < σ - 1 := sub_pos.mpr hσ
  have he : -(σ - 1) - 1 = -σ := by ring
  have hs := Analysis.summable_logPower_envelope hr
  rw [he] at hs
  exact
    hs.of_nonneg_of_le
      (fun n ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))
      (vonMangoldt_div_rpow_le_envelope)

/-- For real coefficients and positive real exponent, the complex L-series is the
real embedding of the real-power Dirichlet sum. Compare terms, including the
zero index, and commute the real embedding with the infinite sum. -/
theorem lSeries_ofReal_eq_tsum_div_rpow (f : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    LSeries (fun n ↦ (f n : ℂ)) (σ : ℂ) = (((∑' n : ℕ, f n / (n : ℝ) ^ σ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, Nat.cast_zero, Real.zero_rpow hσ.ne', div_zero,
      Complex.ofReal_zero]
  · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ←
      Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div]

/-- For sigma greater than one, the von Mangoldt Dirichlet sum equals the
logarithmic Dirichlet sum divided by the power Dirichlet sum. Use the Euler
logarithmic-derivative identity and termwise differentiation of the constant-one
L-series. This keeps the denominator instead of bounding it by one. -/
theorem tsum_vonMangoldt_eq_log_ratio {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) =
      (∑' n : ℕ, Real.log n / (n : ℝ) ^ σ) / (∑' n : ℕ, 1 / (n : ℝ) ^ σ) := by
  have he := ArithmeticFunction.LSeries_vonMangoldt_eq (s := (σ : ℂ)) hσ
  have ha : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (σ : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hσ
  rw [LSeries_deriv ha, neg_neg] at he
  have hlog : LSeries.logMul (1 : ℕ → ℂ) = (fun n : ℕ ↦ (Real.log n : ℂ)) := by
    funext n
    simp only [LSeries.logMul, Pi.one_apply, mul_one, ← Complex.ofReal_natCast,
      Complex.ofReal_log (Nat.cast_nonneg n)]
  have hone : (1 : ℕ → ℂ) = (fun _ ↦ ((1 : ℝ) : ℂ)) := rfl
  rw [hlog, hone, lSeries_ofReal_eq_tsum_div_rpow _ (zero_lt_one.trans hσ),
    lSeries_ofReal_eq_tsum_div_rpow _ (zero_lt_one.trans hσ),
    lSeries_ofReal_eq_tsum_div_rpow _ (zero_lt_one.trans hσ), ← Complex.ofReal_div] at he
  exact Complex.ofReal_injective he

/-- For positive r, the von Mangoldt series at 1+r is at most
(r^(-2)+1/(r+1))/(1+2^(-r)/r). Bound the logarithmic numerator by its integral
plus two initial terms, and keep an integral lower bound for the power denominator.
The estimate is unconditional and supplies a sharper ordinary L-function allowance. -/
theorem tsum_vonMangoldt_le_euler_ratio {r : ℝ} (hr : 0 < r) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + r)) ≤
      (r⁻¹ ^ 2 + (r + 1)⁻¹) / (1 + (2 : ℝ) ^ (-r) / r) := by
  have hs : 1 < 1 + r := by linarith only [hr]
  rw [tsum_vonMangoldt_eq_log_ratio hs]
  have hp : -(1 + r) = -r - 1 := by ring
  have hd : (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + r)) = ∑' n : ℕ, (n : ℝ) ^ (-r - 1) := by
    apply tsum_congr
    intro n
    rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n), hp]
  have hn :
    (∑' n : ℕ, Real.log n / (n : ℝ) ^ (1 + r)) = ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-r - 1) := by
    apply tsum_congr
    intro n
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), hp]
  rw [hd, hn]
  have hlo := Analysis.one_add_two_rpow_div_le_tsum hr
  have hpos : 0 < 1 + (2 : ℝ) ^ (-r) / r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (Real.rpow_nonneg (by norm_num only : (0 : ℝ) ≤ 2) _) hr.le)
  have hnumer :=
    add_nonneg (sq_nonneg r⁻¹) (inv_nonneg.mpr (by linarith only [hr] : (0 : ℝ) ≤ r + 1))
  exact
    (div_le_div_of_nonneg_right (Analysis.tsum_logPower_le hr) (hpos.le.trans hlo)).trans
      (div_le_div_of_nonneg_left hnumer hpos hlo)

end PseudoPrime.AnalyticNumberTheory.Arithmetic
