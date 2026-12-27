/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Norm

/-! # Certified rational rounding of finite Euler products -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Input: a pair of rational numbers. Output: the complex number with those components.
Role: give executable rational node calculations a precise complex interpretation. -/
def rationalComplexCast (z : ℚ × ℚ) : ℂ :=
  ⟨z.1, z.2⟩

/-- Input: two rational component pairs. Output: their complex product in components.
Role: compute finite products using exact rational arithmetic. -/
def rationalComplexMul (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Input: a natural grid denominator G and rational value.
Output: floor(G*q)/G. Role: bound intermediate denominator growth in product certificates. -/
def rationalGridFloor (G : ℕ) (q : ℚ) : ℚ :=
  (⌊q * (G : ℚ)⌋ : ℚ) / (G : ℚ)

/-- Input: a grid denominator and rational component pair.
Output: the two components rounded downward on that grid.
Role: control certificate size with a proved complex norm error. -/
def rationalComplexRound (G : ℕ) (z : ℚ × ℚ) : ℚ × ℚ :=
  (rationalGridFloor G z.1, rationalGridFloor G z.2)

/-- Input: two rational component pairs.
Claim: component multiplication agrees with complex multiplication.
Proof: compare real and imaginary parts and commute rational casts.
Role: verify rational computations against their complex meaning. -/
theorem rationalComplexCast_mul (z w : ℚ × ℚ) :
    rationalComplexCast (rationalComplexMul z w) =
      rationalComplexCast z * rationalComplexCast w := by
  apply Complex.ext
  · simp only [rationalComplexCast, rationalComplexMul, Rat.cast_sub, Rat.cast_mul, Complex.mul_re]
  · simp only [rationalComplexCast, rationalComplexMul, Rat.cast_add, Rat.cast_mul, Complex.mul_im]

/-- Input: a positive grid denominator and rational value.
Claim: the absolute rounding error is at most 1/G.
Proof: use the two defining inequalities for the integer floor.
Role: certify every component rounding operation. -/
theorem rationalGridFloor_error {G : ℕ} (hG : 0 < G) (q : ℚ) :
    |q - rationalGridFloor G q| ≤ 1 / (G : ℚ) := by
  have hg : (0 : ℚ) < G := Nat.cast_pos.mpr hG
  have he : (q - rationalGridFloor G q) * (G : ℚ) = q * G - (⌊q * (G : ℚ)⌋ : ℚ) := by
    rw [rationalGridFloor, sub_mul, div_mul_cancel₀ _ hg.ne']
  have hn : 0 ≤ q - rationalGridFloor G q := by
    apply (mul_nonneg_iff_of_pos_right hg).mp
    rw [he]
    exact sub_nonneg.mpr (Int.floor_le _)
  rw [abs_of_nonneg hn]
  apply (le_div_iff₀ hg).mpr
  rw [he]
  linarith only [Int.lt_floor_add_one (q * (G : ℚ))]

/-- Input: a positive grid denominator and rational complex value.
Claim: the complex rounding error is at most 2/G.
Proof: bound the norm by the sum of the two component errors.
Role: supply the local multiplication error for contractive products. -/
theorem norm_rationalComplexRound_error {G : ℕ} (hG : 0 < G) (z : ℚ × ℚ) :
    ‖rationalComplexCast (rationalComplexRound G z) - rationalComplexCast z‖ ≤ 2 / (G : ℝ) := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (rationalGridFloor_error hG z.1)
  have hi := (Rat.cast_le (K := ℝ)).mpr (rationalGridFloor_error hG z.2)
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hr hi
  have hn :=
    Complex.norm_le_abs_re_add_abs_im
      (rationalComplexCast (rationalComplexRound G z) - rationalComplexCast z)
  simp only [rationalComplexCast, rationalComplexRound, Complex.sub_re, Complex.sub_im] at hn
  rw [abs_sub_comm (rationalGridFloor G z.1 : ℝ), abs_sub_comm (rationalGridFloor G z.2 : ℝ)] at hn
  have he : (2 : ℝ) / G = 1 / G + 1 / G := by ring
  rw [he]
  exact hn.trans (add_le_add hr hi)

end PseudoPrime.Analysis
