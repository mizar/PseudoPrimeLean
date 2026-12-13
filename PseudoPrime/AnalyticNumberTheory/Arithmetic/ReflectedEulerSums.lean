/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ReflectedEulerGammaInversion
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MangoldtDirichletBounds

/-! # Euler-series cancellation after negative-strip Gamma inversion -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For positive x and complex coefficients bounded by Mangoldt weights, each
inverted Euler term is dominated by the square-power Mangoldt majorant.
Multiply the kernel estimate by the coefficient norm. This supports absolute convergence. -/
theorem norm_reflectedEulerTerm_le {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) (n : ℕ) :
    ‖a n * (Analysis.reflectedEulerKernel x n : ℂ)‖ ≤
      (1 / (x * Real.sqrt x)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he :=
    mul_le_mul (ha n) (Analysis.abs_reflectedEulerKernel_le hx n) (abs_nonneg _)
      ArithmeticFunction.vonMangoldt_nonneg
  exact he.trans_eq (by ring)

/-- For positive x and coefficients bounded by Mangoldt weights, the actual
inverted Euler series is summable. Dominate norms by the convergent Mangoldt
series at exponent two. This justifies the subsequent infinite norm bound. -/
theorem summable_reflectedEulerTerms {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) :
    Summable (fun n ↦ a n * (Analysis.reflectedEulerKernel x n : ℂ)) := by
  have hs := summable_vonMangoldt_div_rpow (by norm_num only : (1 : ℝ) < 2)
  simp only [Real.rpow_two] at hs
  exact
    (hs.mul_left (1 / (x * Real.sqrt x))).of_norm_bounded
      (fun n ↦ norm_reflectedEulerTerm_le hx a ha n)

/-- For positive x and Mangoldt-dominated coefficients, the inverted Euler sum
has norm at most the exponent-two Mangoldt series divided by x sqrt x.
Use absolute convergence before comparing infinite sums. This retains the scale saving. -/
theorem norm_tsum_reflectedEulerTerms_le {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) :
    ‖∑' n, a n * (Analysis.reflectedEulerKernel x n : ℂ)‖ ≤
      (1 / (x * Real.sqrt x)) * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
  have hs := summable_vonMangoldt_div_rpow (by norm_num only : (1 : ℝ) < 2)
  simp only [Real.rpow_two] at hs
  have hn := norm_tsum_le_tsum_norm (summable_reflectedEulerTerms hx a ha).norm
  have hb :=
    Summable.tsum_le_tsum (fun n ↦ norm_reflectedEulerTerm_le hx a ha n)
      (summable_reflectedEulerTerms hx a ha).norm (hs.mul_left (1 / (x * Real.sqrt x)))
  rw [tsum_mul_left] at hb
  exact hn.trans hb

/-- For any complex Dirichlet character and positive scale, the inverted Euler
series has norm at most 1/(x sqrt x), without GRH or primitivity. Character norms
are at most one, and the certified Euler-ratio bound at exponent two is at most one.
This supplies a conductor-free candidate for the ordinary Euler part of the left contour. -/
theorem norm_twisted_reflectedEuler_tsum_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) :
    ‖∑' n : ℕ,
          (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            (Analysis.reflectedEulerKernel x n : ℂ)‖ ≤
      1 / (x * Real.sqrt x) := by
  have ha :
    ∀ n : ℕ, ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact
      (mul_le_mul_of_nonneg_right (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg).trans_eq
        (one_mul _)
  have hb :=
    norm_tsum_reflectedEulerTerms_le hx (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ha
  have he := tsum_vonMangoldt_le_euler_ratio (by norm_num only : (0 : ℝ) < 1)
  norm_num only [Real.rpow_neg_one, one_add_one_eq_two, inv_one, one_pow, Nat.cast_ofNat,
    Real.rpow_two] at he
  have hm :=
    mul_le_mul_of_nonneg_left he (div_nonneg zero_le_one (mul_nonneg hx.le (Real.sqrt_nonneg x)))
  exact hb.trans (by linarith only [hm])

/-- For any Dirichlet character, positive x, and a Gamma line between minus one and zero,
the actual termwise inverse-Mellin Euler series has norm at most 1/(x sqrt x).
Identify every positive-index term with the reflected kernel and discard the zero Mangoldt
term. This is the infinite-series interface; exchange with the full contour integral is separate. -/
theorem norm_twisted_negativeGamma_inversion_tsum_le {q : ℕ} (χ : DirichletCharacter ℂ q) {c x : ℝ}
    (hlo : -1 < c) (hhi : c < 0) (hx : 0 < x) :
    ‖∑' n : ℕ,
          (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            (((1 / ((n : ℝ) * Real.sqrt x) : ℝ) : ℂ) *
              mellinInv c Complex.Gamma (((n : ℝ) * x)⁻¹))‖ ≤
      1 / (x * Real.sqrt x) := by
  have he :
    (fun n : ℕ ↦
        (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          (((1 / ((n : ℝ) * Real.sqrt x) : ℝ) : ℂ) * mellinInv c Complex.Gamma (((n : ℝ) * x)⁻¹))) =
      fun n : ℕ ↦
      (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) * (Analysis.reflectedEulerKernel x n : ℂ) := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero, zero_mul]
    · rw [Analysis.reflectedEulerKernel_eq_mellinInv hlo hhi hx (Nat.pos_of_ne_zero hn)]
  rw [he]
  exact norm_twisted_reflectedEuler_tsum_le χ hx

end PseudoPrime.AnalyticNumberTheory.Arithmetic
