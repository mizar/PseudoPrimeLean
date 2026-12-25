/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpDigits
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Rounded complex multiplication for the transform inputs -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Decode an integer pair at scale 2^80. Both coordinates use the same
scale throughout the block rotations and the Taylor updates. -/
noncomputable def chirpDecode (x : ℤ × ℤ) : ℂ :=
  chirpValue x.1 x.2

/-- Multiply two binary fixed-point pairs and divide by n, rounding each
coordinate only once. The case n = 1 advances a block, while n = j + 1
produces the next Taylor coefficient from the residual multiplier. -/
def chirpMulDiv (x y : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  let b := (n : ℤ) * 2 ^ 79
  (Analysis.chirpRound (x.1 * y.1 - x.2 * y.2) b, Analysis.chirpRound (x.1 * y.2 + x.2 * y.1) b)

/-- One real component after division and rescaling differs from the
exact value by at most half a unit. Positivity is needed only for b. -/
private theorem component_error (x b : ℤ) (hb : 0 < b) :
    |(Analysis.chirpRound x b : ℝ) / 2 ^ 80 - (x : ℝ) / (2 * b * 2 ^ 80)| ≤ 1 / (2 * 2 ^ 80) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hu := round_residual x b hb
  rw [← div_div (x : ℝ), ← sub_div, sub_div' (mul_pos two_pos hp).ne', abs_div, abs_div,
    abs_of_pos (mul_pos two_pos hp), abs_of_pos (by norm_num only : (0 : ℝ) < 2 ^ 80),
    div_le_iff₀ (by norm_num only : (0 : ℝ) < 2 ^ 80), div_le_iff₀ (mul_pos two_pos hp)]
  linarith only [hu]

/-- The two component errors add to at most one unit in complex norm. -/
private theorem pair_error (x y b : ℤ) (hb : 0 < b) :
    ‖chirpValue (Analysis.chirpRound x b) (Analysis.chirpRound y b) -
          ((x : ℂ) + y * Complex.I) / (↑(2 * (b : ℝ) * 2 ^ 80 : ℝ) : ℂ)‖ ≤
      1 / 2 ^ 80 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [chirpValue, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.intCast_re,
    Complex.intCast_im, neg_zero, add_zero, zero_add]
  linarith only [component_error x b hb, component_error y b hb]

/-- The exact real and imaginary numerators give the product over
the common denominator n times 2^160. -/
private theorem product_eq (x y : ℤ × ℤ) (n : ℕ) :
    chirpDecode x * (chirpDecode y / n) =
      ((↑(x.1 * y.1 - x.2 * y.2) : ℂ) + (↑(x.1 * y.2 + x.2 * y.1) : ℂ) * Complex.I) /
        (↑(2 * (↑((n : ℤ) * 2 ^ 79 : ℤ) : ℝ) * 2 ^ 80 : ℝ) : ℂ) := by
  unfold chirpDecode chirpValue
  rw [div_div, div_mul_div_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Int.cast_mul,
    Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Complex.ofReal_natCast, Int.cast_add,
    Int.cast_sub]
  congr 1
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring

/-- For a positive divisor, an integer update has error at most 2^(-80)
relative to multiplication by the decoded multiplier divided by n. -/
theorem chirp_mul_div_error (x y : ℤ × ℤ) {n : ℕ} (hn : 0 < n) :
    ‖chirpDecode (chirpMulDiv x y n) - chirpDecode x * (chirpDecode y / n)‖ ≤ 1 / 2 ^ 80 := by
  rw [product_eq]
  have hb : (0 : ℤ) < n * 2 ^ 79 := mul_pos (Nat.cast_pos.mpr hn) (by decide)
  exact pair_error _ _ _ hb

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
