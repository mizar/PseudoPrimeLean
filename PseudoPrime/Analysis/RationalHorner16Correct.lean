/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RationalHorner16

/-! # Correctness of Horner exponential polynomials -/

public section

namespace PseudoPrime.Analysis

/-- The rational pair is determined by its complex value. Recover each
coordinate by injectivity of the rational cast into the reals. -/
private theorem pair_of_cast_eq {z w : ℚ × ℚ} (h : rationalComplexCast z = rationalComplexCast w) :
    z = w := by
  exact
    Prod.ext (Rat.cast_injective (congrArg Complex.re h))
      (Rat.cast_injective (congrArg Complex.im h))

/-- The unit pair maps to the complex unit, the constant term in every row. -/
private theorem cast_horner_one : rationalComplexCast (1, 0) = 1 := by
  simp only [rationalComplexCast, Rat.cast_one, Rat.cast_zero]
  rfl

/-- Dividing the Horner row at offset j by j! absorbs the next factor
into (j+1)!. Only this scalar identity requires ring normalization. -/
private theorem horner_succ_cast (z : ℚ × ℚ) (n j : ℕ) :
    rationalComplexCast (rationalExpHorner z (n + 1) j) / (j.factorial : ℂ) =
      1 / (j.factorial : ℂ) +
        rationalComplexCast z *
          (rationalComplexCast (rationalExpHorner z n (j + 1)) / ((j + 1).factorial : ℂ)) := by
  rw [rationalExpHorner, rationalComplexCast_add, rationalComplexCast_scale, cast_horner_one,
    rationalComplexCast_mul, Nat.factorial_succ, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
  simp only [Rat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

/-- After dividing by the factorial of the starting offset the n+1 terms
have denominators (j+i)!. Induct on the depth and reindex the tail once. -/
private theorem horner_cast_sum (z : ℚ × ℚ) (n j : ℕ) :
    rationalComplexCast (rationalExpHorner z n j) / (j.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1), rationalComplexCast z ^ i / ((j + i).factorial : ℂ) := by
  induction n generalizing j with
  | zero => rw [rationalExpHorner, cast_horner_one, Finset.sum_range_one, pow_zero, Nat.add_zero]
  | succ n
    ih =>
    rw [horner_succ_cast, Finset.sum_range_succ', pow_zero, Nat.add_zero, ih, Finset.mul_sum,
      add_comm]
    apply congrArg (· + (1 / (j.factorial : ℂ)))
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [pow_succ', mul_div_assoc, Nat.add_right_comm j 1 i, Nat.add_assoc]

/-- At offset zero the cast of the entire recurrence is the ordinary
Taylor sum. The phase and real specializations share this identity. -/
private theorem horner_cast_zero (z : ℚ × ℚ) (n : ℕ) :
    rationalComplexCast (rationalExpHorner z n 0) =
      ∑ i ∈ Finset.range (n + 1), rationalComplexCast z ^ i / (i.factorial : ℂ) := by
  simpa only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.zero_add] using horner_cast_sum z n 0

/-- For a rational phase and any depth n, the Horner pair at imaginary
argument equals the Taylor polynomial with n+1 terms. Cast to complex numbers
to reuse the same induction at every precision. -/
theorem rational_horner_phase_poly (v : ℚ) (n : ℕ) :
    rationalExpHorner (0, v) n 0 = rationalPhaseTaylor v (n + 1) := by
  have he : rationalComplexCast (0, v) = Complex.I * (v : ℂ) := by
    apply Complex.ext
    · simp only [rationalComplexCast, Rat.cast_zero, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ratCast_re, Complex.ratCast_im, zero_mul, mul_zero, sub_zero]
    · simp only [rationalComplexCast, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ratCast_re, Complex.ratCast_im, zero_mul, one_mul, zero_add]
  apply pair_of_cast_eq
  rw [horner_cast_zero, he, rationalPhaseTaylor_cast]

/-- The same induction at a real argument proves the real Taylor identity.
The real exponential evaluator uses depth fifteen. -/
private theorem rational_horner_real_poly (v : ℚ) (n : ℕ) :
    rationalExpHorner (v, 0) n 0 = rationalRealExpTaylor v (n + 1) := by
  have he : rationalComplexCast (v, 0) = (v : ℂ) := by
    apply Complex.ext <;>
      simp only [rationalComplexCast, Rat.cast_zero, Complex.ratCast_re, Complex.ratCast_im]
  apply pair_of_cast_eq
  rw [horner_cast_zero, he, rational_real_exp_taylor_cast]

/-- For every rational phase and every grid and squaring count, the Horner evaluator equals
the existing 16-term rounded phase evaluator. Equality follows from the fixed polynomial
identity before the common rounding and squaring steps. -/
theorem rational_horner_phase_eq (G : ℕ) (v : ℚ) (k : ℕ) :
    rationalHornerPhase16 G v k = rationalScaledPhase G v 16 k := by
  rw [rationalHornerPhase16, rationalScaledPhase, rational_horner_phase_poly]

/-- For every rational exponent and every grid and squaring count, the Horner evaluator
equals the existing 16-term rounded real-exponential evaluator. The common rounded squaring
then preserves the polynomial identity. -/
theorem rational_horner_real_eq (G : ℕ) (v : ℚ) (k : ℕ) :
    rationalHornerRealExp16 G v k = rationalScaledRealExp G v 16 k := by
  rw [rationalHornerRealExp16, rationalScaledRealExp, rational_horner_real_poly]

/-- Rounded squaring preserves a zero imaginary component. -/
private theorem rounded_square_iter_imag_zero (G k : ℕ) {z : ℚ × ℚ} (hz : z.2 = 0) :
    (rationalRoundedSquareIter G z k).2 = 0 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    simp only [rationalRoundedSquareIter, rationalRoundedSquare, rationalComplexRound,
      rationalComplexMul, ih, mul_zero, zero_mul, add_zero, rationalGridFloor, Int.floor_zero,
      Int.cast_zero, zero_div]

/-- The rounded 16-term Horner real exponential has zero imaginary component
for every grid, exponent and squaring count. -/
theorem rational_horner_real_imag_zero (G : ℕ) (v : ℚ) (k : ℕ) :
    (rationalHornerRealExp16 G v k).2 = 0 := by
  rw [rational_horner_real_eq, rationalScaledRealExp]
  apply rounded_square_iter_imag_zero
  simp only [rationalComplexRound, rationalRealExpTaylor, rationalGridFloor, zero_mul,
    Int.floor_zero, Int.cast_zero, zero_div]

end PseudoPrime.Analysis
