/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Gram identity for real frequencies -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For a finite real spectrum a and real weights b, evaluate the weighted
complex exponential sum at the real argument u. Equal frequencies remain
separate, so the same formula applies to symmetric powers and multiple zeros. -/
noncomputable def phaseExponential (b a : ι → ℝ) (u : ℝ) : ℂ :=
  ∑ i, (b i : ℂ) * Complex.exp ((u * a i : ℝ) * Complex.I)

/-- With arbitrary real weights the value at zero is their total.
Evaluate the exponential first and then move the real embedding through
the sum, for the diagonal terms in the Gram identity. -/
theorem phaseExponential_zero (b a : ι → ℝ) : phaseExponential b a 0 = ((∑ i, b i : ℝ) : ℂ) := by
  simp only [phaseExponential, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_sum]

/-- For two real phases and real weights, the real part of a conjugate
product is the product of the weights times the cosine of the difference.
Collect the two exponentials before taking the real part. -/
private theorem phase_inner_re (b c x y : ℝ) :
    ((b * Complex.exp (x * Complex.I)) * starRingEnd ℂ (c * Complex.exp (y * Complex.I))).re =
      b * c * Real.cos (x - y) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, ←
    Complex.ofReal_sub, ← Complex.ofReal_mul]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- At every real argument the squared magnitude is a cosine sum over
ordered pairs. Expand the product with its conjugate, retaining repeated
frequencies for the interchange of the sample and frequency pairs. -/
theorem phaseExponential_sq (b a : ι → ℝ) (u : ℝ) :
    ‖phaseExponential b a u‖ ^ 2 = ∑ p : ι × ι, b p.1 * b p.2 * Real.cos (u * (a p.1 - a p.2)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    phaseExponential, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [Complex.re_sum, phase_inner_re, mul_sub]

/-- Negating the argument leaves the magnitude squared unchanged.
Use the evenness of each cosine to reduce a difference of sampled
indices to a positive lag. -/
theorem phaseExponential_neg_sq (b a : ι → ℝ) (u : ℝ) :
    ‖phaseExponential b a (-u)‖ ^ 2 = ‖phaseExponential b a u‖ ^ 2 := by
  simp only [phaseExponential_sq, neg_mul, Real.cos_neg]

/-- For two finite real families a and t, summing the squared magnitudes
at differences of t equals a weighted sum of nonnegative squares at
differences of a. Expand both sides into cosines and swap the finite sums. -/
theorem phase_gram_identity (b a : ι → ℝ) (t : κ → ℝ) :
    ∑ p : κ × κ, ‖phaseExponential b a (t p.1 - t p.2)‖ ^ 2 =
      ∑ r : ι × ι, b r.1 * b r.2 * ‖phaseExponential (fun _ => 1) t (a r.1 - a r.2)‖ ^ 2 := by
  simp only [phaseExponential_sq, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [mul_comm (t p.1 - t p.2)]

/-- For nonnegative b, the diagonal at frequency i contributes
b(i)^2 times the square of the sample count. Keep that single term
since every other term of its row is nonnegative. -/
private theorem phase_gram_diagonal (b a : ι → ℝ) (t : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (i : ι) :
    b i ^ 2 * (Fintype.card κ : ℝ) ^ 2 ≤
      ∑ j, b i * b j * ‖phaseExponential (fun _ => 1) t (a i - a j)‖ ^ 2 := by
  refine
    le_trans ?_
      (Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (hb i) (hb j)) (sq_nonneg _))
        (Finset.mem_univ i))
  rw [sub_self, phaseExponential_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, sq (b i)]

/-- For nonnegative weights and any finite real sampling family t, the
sum over its ordered differences dominates the squared sample count
times the sum of squared weights. Apply the Gram identity and its diagonal. -/
theorem phase_gram_lower (b a : ι → ℝ) (t : κ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, b i ^ 2) * (Fintype.card κ : ℝ) ^ 2 ≤
      ∑ p : κ × κ, ‖phaseExponential b a (t p.1 - t p.2)‖ ^ 2 := by
  rw [phase_gram_identity, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => phase_gram_diagonal b a t hb i)

end PseudoPrime.Analysis
