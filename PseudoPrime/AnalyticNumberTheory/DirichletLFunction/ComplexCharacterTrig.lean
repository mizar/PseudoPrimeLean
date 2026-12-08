/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.Basic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrigonometricComparison

/-! # Trigonometric Euler comparison for complex Dirichlet characters -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- The unit phase contributed by height `t` to a positive Dirichlet
series index. It moves the complex character value to the real-axis weight. -/
private noncomputable def twistPhase (t : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- Separate the positive real-axis Mangoldt weight from the complex
character and height phase, then take the real part. -/
private theorem twisted_mangoldt_term_re {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun k : ℕ ↦ χ k * (ArithmeticFunction.vonMangoldt k : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re =
      (χ n * twistPhase t n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, ArithmeticFunction.map_zero, zero_div, mul_zero]
  have he :
    LSeries.term (fun k : ℕ ↦ χ k * (ArithmeticFunction.vonMangoldt k : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n =
      χ n * twistPhase t n * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      div_eq_mul_inv, ← Complex.cpow_neg]
    simp only [twistPhase, neg_mul]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The real parts of the phased Euler terms sum to the negative real
logarithmic derivative at the shifted argument. -/
private theorem hasSum_twisted_mangoldt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : 1 < σ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ (χ n * twistPhase t n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ))
      (-(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by
    simpa only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero] using hσ
  have hz := Complex.reCLM.hasSum (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  have he :
    ((fun n : ℕ ↦ χ n) * fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) =
      (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
    rfl
  rw [← LSeries, he, LSeries_mangoldt_eq_neg_logDeriv χ hs] at hz
  simpa only [Complex.reCLM_apply, twisted_mangoldt_term_re, neg_div, ← logDeriv_apply,
    Complex.neg_re, s] using hz

/-- At a positive index, doubling the height squares the phase. -/
private theorem twistPhase_two_mul {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    twistPhase (2 * t) n = (twistPhase t n) ^ 2 := by
  rw [twistPhase, twistPhase, pow_two, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- The phase at a positive index has norm at most one because its
exponent has real part zero. -/
private theorem norm_twistPhase_le_one {n : ℕ} (hn : n ≠ 0) (t : ℝ) : ‖twistPhase t n‖ ≤ 1 := by
  rw [twistPhase, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, neg_zero, zero_mul, sub_zero, Real.rpow_zero, le_refl]

/-- For any Dirichlet character, the weighted negative real logarithmic
derivatives of zeta at height zero, the character at height `t`, and
its square at height `2t` have nonnegative sum with weights `3, 4, 1`.
The polynomial in each phased character value is nonnegative on the unit disk. -/
public theorem three_four_one_complex_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : 1 < σ) (t : ℝ) :
    0 ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re -
        4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
        (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
  have hz := RiemannZeta.neg_re_logDeriv_eq_cos_sum hσ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at hz
  have h0 := RiemannZeta.summable_vonMangoldt_div_rpow hσ
  have h1 := hasSum_twisted_mangoldt_re χ hσ t
  have h2 := hasSum_twisted_mangoldt_re (χ ^ 2) hσ (2 * t)
  have hn :=
    tsum_nonneg (L := SummationFilter.unconditional ℕ) fun n : ℕ ↦
      show
        0 ≤
          3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) +
            4 * ((χ n * twistPhase t n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ)) +
            ((χ ^ 2) n * twistPhase (2 * t) n).re * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ)
        from by
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [ArithmeticFunction.map_zero, zero_div, mul_zero, add_zero, le_rfl]
        let z := χ n * twistPhase t n
        have hzn : ‖z‖ ≤ 1 := by
          rw [show z = χ n * twistPhase t n from rfl, norm_mul]
          exact
            (mul_le_mul (χ.norm_le_one n) (norm_twistPhase_le_one hn t) (norm_nonneg _)
                  zero_le_one).trans_eq
              (one_mul _)
        have hnorm : Complex.normSq z ≤ 1 := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith only [hzn, norm_nonneg z]
        rw [Complex.normSq_apply] at hnorm
        have hp : (χ ^ 2) n * twistPhase (2 * t) n = z ^ 2 := by
          rw [twistPhase_two_mul hn, pow_two, MulChar.mul_apply, ← pow_two]
          exact (mul_pow (χ n) (twistPhase t n) 2).symm
        have hpoly : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
          rw [pow_two, Complex.mul_re z z]
          nlinarith only [hnorm, sq_nonneg (z.re + 1)]
        rw [hp]
        convert
          mul_nonneg hpoly
            (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
              (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) using
          1
        ring
  rw [((h0.mul_left 3).add (h1.summable.mul_left 4)).tsum_add h2.summable,
    (h0.mul_left 3).tsum_add (h1.summable.mul_left 4), h0.tsum_mul_left, h1.summable.tsum_mul_left,
    ← hz, h1.tsum_eq, h2.tsum_eq] at hn
  linarith only [hn]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
