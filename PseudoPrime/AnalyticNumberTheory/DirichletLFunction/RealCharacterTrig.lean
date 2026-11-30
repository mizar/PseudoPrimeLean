/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.Basic
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrigonometricComparison

/-! # Trigonometric comparison for real Dirichlet characters -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- Multiplying a Mangoldt coefficient by a real character value multiplies
the cosine-weighted real part by the same value, including the zero term. -/
private theorem real_twist_term {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ)
    (hχ : (χ n).im = 0) :
    (LSeries.term (fun k : ℕ ↦ χ k * (ArithmeticFunction.vonMangoldt k : ℂ))
          ((σ : ℂ) + t * Complex.I) n).re =
      (χ n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (t * Real.log n)) := by
  rw [← RiemannZeta.vonMangoldt_term_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, mul_div_assoc, Complex.mul_re, hχ,
    zero_mul, sub_zero]

/-- For a real character and real part greater than one, the cosine-weighted
twisted Mangoldt series sums to the negative real logarithmic derivative. -/
theorem hasSum_real_twist_cos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : ∀ n : ℕ, (χ n).im = 0) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (χ n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (t * Real.log n)))
      (-(logDeriv χ.LFunction ((σ : ℂ) + t * Complex.I)).re) := by
  let s : ℂ := (σ : ℂ) + t * Complex.I
  have hs : 1 < s.re := by
    simpa only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hσ
  have h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hh := (Complex.reCLM.hasSum h.hasSum)
  have he :
    ((fun n : ℕ ↦ χ n) * fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) =
      (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
    rfl
  rw [← LSeries, he, LSeries_mangoldt_eq_neg_logDeriv χ hs] at hh
  simpa only [Complex.reCLM_apply, Pi.mul_apply, real_twist_term χ σ t _ (hχ _), neg_div,
    ← logDeriv_apply, Complex.neg_re, s] using hh

/-- The three-four-one Euler combination with the real character at height
`t` and the zeta function at heights zero and `2t` is nonnegative. The
summand is certified using the square of the sum of the character value and
the cosine, and the norm bound on character values. -/
theorem three_four_one_real_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : ∀ n : ℕ, (χ n).im = 0) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re -
        4 * (logDeriv χ.LFunction ((σ : ℂ) + t * Complex.I)).re -
        (logDeriv riemannZeta ((σ : ℂ) + (2 * t) * Complex.I)).re := by
  have hz := RiemannZeta.neg_re_logDeriv_eq_cos_sum hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at hz
  have h2 := RiemannZeta.neg_re_logDeriv_eq_cos_sum hσ (2 * t)
  have hs0 := RiemannZeta.summable_vonMangoldt_div_rpow hσ
  have hs1 := hasSum_real_twist_cos χ hχ hσ t
  have hs2 := RiemannZeta.summable_vonMangoldt_cos hσ (2 * t)
  have hn :=
    tsum_nonneg (L := SummationFilter.unconditional ℕ) fun n : ℕ ↦
      show
        0 ≤
          3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
            4 *
              ((χ n).re *
                (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (t * Real.log n))) +
            ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos ((2 * t) * Real.log n)
        from by
        have ha := (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)
        have ha2 : (χ n).re ^ 2 ≤ 1 := by
          obtain ⟨hlo, hhi⟩ := abs_le.mp ha
          nlinarith only [mul_nonneg (sub_nonneg.mpr hhi)
              (by linarith only [hlo] : 0 ≤ 1 + (χ n).re)]
        have hb :
          0 ≤ 3 + 4 * (χ n).re * Real.cos (t * Real.log n) + Real.cos ((2 * t) * Real.log n) := by
          rw [mul_assoc 2 t (Real.log n), Real.cos_two_mul]
          nlinarith only [ha2, sq_nonneg ((χ n).re + Real.cos (t * Real.log n))]
        have hw :=
          div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
        convert mul_nonneg hw hb using 1
        ring
  rw [((hs0.mul_left 3).add (hs1.summable.mul_left 4)).tsum_add hs2,
    (hs0.mul_left 3).tsum_add (hs1.summable.mul_left 4), hs0.tsum_mul_left,
    hs1.summable.tsum_mul_left, ← hz, hs1.tsum_eq, ← h2] at hn
  norm_num only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hn
  linarith only [hn]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
