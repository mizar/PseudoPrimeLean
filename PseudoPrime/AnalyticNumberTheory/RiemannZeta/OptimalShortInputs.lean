/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalIntegerTrace
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortArithmetic
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortMul
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # Rounded rational inputs for the 48-bit correction -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A rounded rational coordinate has error at most half a unit.
The integer remainder bound applies to either sign of the numerator. -/
theorem short_fraction_error (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |(shortFraction a d : ℝ) / 2 ^ 48 - (a : ℝ) / d| ≤ 1 / 2 ^ 49 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have h := round_residual (a * 2 ^ 49) d hd
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hn : (0 : ℝ) < 2 ^ 48 := by norm_num only
  rw [div_sub_div _ _ hn.ne' hp.ne', abs_div, abs_of_pos (mul_pos hn hp),
    div_le_iff₀ (mul_pos hn hp), shortFraction]
  rw [← mul_le_mul_iff_right₀ (by norm_num only : (0 : ℝ) < 2)]
  have ht (y : ℝ) : 2 * |y| = |2 * y| := by
    rw [abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  rw [ht]
  ring_nf at h ⊢
  exact h

/-- If the exact real and imaginary parts are rational fractions,
rounding the two independently costs at most one unit in norm. -/
theorem short_pair_error {z : ℂ} {a b d e : ℤ} (hd : 0 < d) (he : 0 < e) (hr : z.re = (a : ℝ) / d)
    (hi : z.im = (b : ℝ) / e) :
    ‖shortDecode (shortFraction a d, shortFraction b e) - z‖ ≤ 1 / 2 ^ 48 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, (short_coords _).1, (short_coords _).2, hr, hi]
  refine (add_le_add (short_fraction_error a hd) (short_fraction_error b he)).trans ?_
  norm_num only

/-- Encode a real rational weight with imaginary part zero. -/
@[expose]
def shortReal (q : ℚ) : ℤ × ℤ :=
  (shortFraction q.num q.den, 0)

/-- Encoding a real weight costs at most half a unit on the real axis
and introduces no imaginary error. -/
theorem short_real_error (q : ℚ) : ‖shortDecode (shortReal q) - (q : ℂ)‖ ≤ 1 / 2 ^ 48 := by
  have he := congrArg (fun a : ℚ => (a : ℝ)) (Rat.num_div_den q)
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at he
  have h := short_fraction_error q.num (show (0 : ℤ) < ↑q.den by exact_mod_cast q.den_pos)
  rw [Int.cast_natCast, he] at h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, (short_coords _).1, (short_coords _).2, Complex.ratCast_re,
    Complex.ratCast_im]
  simp only [shortReal, Int.cast_zero, zero_div, sub_zero, abs_zero, add_zero]
  exact h.trans (by norm_num only)

/-- A positive cutoff makes both denominators positive, so the integer
ratio has complex error at most one binary unit at every step. -/
theorem short_ratio_error {s : ℂ} {t : ℤ} (hr : s.re = 1 / 2) (hi : s.im = t / 10 ^ 9) {N : ℕ}
    (hn : 0 < N) (k : ℕ) :
    ‖shortDecode (shortRatio t N k) - (s + k) / (4 * (N : ℂ))‖ ≤ 1 / 2 ^ 48 := by
  have hp : (0 : ℤ) < N := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast N, ← Complex.ofReal_ofNat 4, ← Complex.ofReal_mul]
  refine
    short_pair_error (mul_pos (by decide) hp) (mul_pos (mul_pos (by decide) hp) (by decide)) ?_ ?_
  · rw [Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re, hr]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_add, Int.cast_one,
      div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [Complex.div_ofReal_im, Complex.add_im, Complex.natCast_im, add_zero, hi]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, div_eq_mul_inv,
      mul_inv_rev]
    ring

/-- The imaginary component contributes a nonnegative square. -/
private theorem short_den_pos (t : ℤ) : 0 < shortDen t := by
  exact add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (by decide) (sq_nonneg t))

/-- Express the common squared norm at height t billionths without
expanding the integer denominator inside the quotient. -/
private theorem short_pole_norm {s : ℂ} {t : ℤ} (hr : s.re = 1 / 2) (hi : s.im = t / 10 ^ 9) :
    Complex.normSq (s - 1) = (shortDen t : ℝ) / (4 * 10 ^ 18) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hr, hi]
  simp only [shortDen, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  ring

/-- The pole approximation meets the one-unit requirement for every
signed height and every cutoff, by clearing its positive denominator. -/
theorem short_pole_error {s : ℂ} {t : ℤ} (hr : s.re = 1 / 2) (hi : s.im = t / 10 ^ 9) (N : ℕ) :
    ‖shortDecode (shortPole t N) - (1 / 2 + (N : ℂ) / (s - 1))‖ ≤ 1 / 2 ^ 48 := by
  have hp := short_den_pos t
  have hd : (0 : ℝ) < shortDen t := by exact_mod_cast hp
  refine short_pair_error (mul_pos (by decide) hp) hp ?_ ?_
  · rw [Complex.add_re, Complex.div_re N (s - 1), Complex.natCast_re, Complex.natCast_im, zero_mul,
      zero_div, add_zero, short_pole_norm hr hi, Complex.sub_re, Complex.one_re, hr,
      div_div_eq_mul_div]
    rw [show ((1 : ℂ) / 2).re = 1 / 2 by
        rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div,
          Complex.ofReal_re]]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [div_add_div _ _ (by norm_num only : (2 : ℝ) ≠ 0) hd.ne']
    congr 1
    ring
  · rw [Complex.add_im, Complex.div_im N (s - 1), Complex.natCast_re, Complex.natCast_im, zero_mul,
      zero_div, zero_sub, short_pole_norm hr hi, Complex.sub_im, Complex.one_im, sub_zero, hi,
      div_div_eq_mul_div]
    rw [show ((1 : ℂ) / 2).im = 0 by
        rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div,
          Complex.ofReal_im]]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      div_eq_mul_inv]
    ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
