/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSample
public import PseudoPrime.Analysis.ChirpRounding
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Integer readout of packed phase transforms -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Integer residual of one nearest division. The remainder identity
gives a half-unit bound without a sign condition on the numerator. -/
private theorem round_residual (x b : ℤ) (hb : 0 < b) :
    |(Analysis.chirpRound x b : ℝ) * (2 * b) - x| ≤ b := by
  have hp : 0 < 2 * b := mul_pos (by decide) hb
  have h : |Analysis.chirpRound x b * (2 * b) - x| ≤ b := by
    unfold Analysis.chirpRound
    have he := Int.emod_add_mul_ediv (x + b) (2 * b)
    exact
      abs_le.mpr
        ⟨by linarith only [he, Int.emod_lt_of_pos (x + b) hp], by
          linarith only [he, Int.emod_nonneg (x + b) hp.ne']⟩
  exact_mod_cast h

/-- The two nearest divisions in one Horner step share one binary unit.
The first rescales the real rotation numerator, the second the previous
accumulator multiplied by the signed grid index. -/
def chirpStep (x h y : ℤ) : ℤ :=
  Analysis.chirpRound x (2 ^ 159) + Analysis.chirpRound (h * y) 1024

/-- One integer Horner step has absolute error at most 2^(-80) after
interpreting the accumulator at scale 2^80 and the input at scale 2^240. -/
theorem chirp_step_error (x h y : ℤ) :
    |(chirpStep x h y : ℝ) / 2 ^ 80 - ((x : ℝ) / 2 ^ 240 + (h : ℝ) / 2048 * ((y : ℝ) / 2 ^ 80))| ≤
      1 / 2 ^ 80 := by
  have hx := round_residual x (2 ^ 159) (by decide)
  have hy := round_residual (h * y) 1024 (by decide)
  rw [Int.cast_pow, Int.cast_ofNat] at hx
  rw [Int.cast_mul, Int.cast_ofNat] at hy
  rw [chirpStep, Int.cast_add]
  rw [show (h : ℝ) / 2048 * ((y : ℝ) / 2 ^ 80) = (h : ℝ) * y / 2 ^ 91 by ring]
  norm_num only at hx hy ⊢
  exact
    abs_le.mpr
      ⟨by linarith only [(abs_le.mp hx).1, (abs_le.mp hy).1], by
        linarith only [(abs_le.mp hx).2, (abs_le.mp hy).2]⟩

/-- Real numerator after multiplying the convolution A+iB by the conjugate
of the tabulated rotation c+id. Its denominator is 2^240. -/
def chirpDot (A B c d : ℤ) : ℤ :=
  A * c + B * d

/-- The four real packed products yield the scaled real part of the
rotated convolution, with no rounding needed for the imaginary part. -/
theorem chirp_dot_eq (a b c d : Fin 4096 → ℤ) (k : Fin 4096) :
    (chirpOutput a b c d k * chirpValue (c k) (-(d k))).re =
      (chirpDot (chirpDigit a c k - chirpDigit b d k) (chirpDigit a d k + chirpDigit b c k) (c k)
            (d k) :
          ℝ) /
        2 ^ 240 := by
  unfold chirpOutput chirpValue chirpDot
  rw [div_mul_div_comm, ← pow_add, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow,
    Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul]
  ring

/-- The conjugate of a tabulated inverse chirp gives the final rotation
with the same error. No second trigonometric check is needed. -/
theorem chirp_conjugate (c d : ℤ) (k : Fin 4096)
    (h : ‖chirpValue c d - (meshChirp k.val)⁻¹‖ ≤ 1 / 2 ^ 80) :
    ‖chirpValue c (-d) - meshChirp k.val‖ ≤ 1 / 2 ^ 80 := by
  have he : (starRingEnd ℂ) (chirpValue c d) = chirpValue c (-d) := by
    simp only [chirpValue, map_div₀, map_add, map_intCast, map_mul, Complex.conj_I, map_pow,
      map_ofNat, Int.cast_neg, mul_neg, neg_mul]
  rw [Complex.inv_eq_conj (norm_meshChirp _), ← Complex.norm_conj, map_sub, he,
    starRingEnd_self_apply] at h
  exact h

/-- Read the exact real numerator of the rotated transform from packed
products at frequency k. The inverse chirp is shared by all degrees. -/
def chirpRead (a b c d : Fin 4096 → ℤ) (k : Fin 4096) : ℤ :=
  chirpDot (chirpDigit a c k - chirpDigit b d k) (chirpDigit a d k + chirpDigit b c k) (c k) (d k)

/-- All eleven integer updates, starting with degree ten. For n ≤ 11
the result approximates the suffix starting at degree 11 - n. -/
def chirpHorner (x : ℕ → ℤ) (h : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => chirpStep (x (10 - n)) h (chirpHorner x h n)

/-- Reindex the backward loop at the desired degree, exposing one
rounded step of the Horner recurrence for a valid degree. -/
theorem chirp_horner_step (x : ℕ → ℤ) (h : ℤ) {j : ℕ} (hj : j < 11) :
    chirpHorner x h (11 - j) = chirpStep (x j) h (chirpHorner x h (11 - (j + 1))) := by
  have hj' : j ≤ 10 := Nat.le_of_lt_succ hj
  rw [show 11 - j = 10 - j + 1 from Nat.succ_sub hj', chirpHorner, Nat.sub_sub_self hj',
    Nat.succ_sub_succ_eq_sub]

/-- Test the real Horner result against a limit in thousandths, reserving
55 millionths for all numerical errors. This uses only integer arithmetic. -/
def chirpBelow (y : ℤ) (limit : ℕ) : Bool :=
  decide (1000000 * |y| + 55 * 2 ^ 80 ≤ (limit : ℤ) * 1000 * 2 ^ 80)

/-- A successful integer comparison gives the required real bound
whenever the scaled approximation is within the reserved error. -/
theorem chirp_below {y : ℤ} {limit : ℕ} {u : ℝ} (h : chirpBelow y limit = true)
    (he : |u - (y : ℝ) / 2 ^ 80| < 0.000055) : |u| ≤ limit / 1000 := by
  have hi : 1000000 * |(y : ℝ)| + 55 * 2 ^ 80 ≤ (limit : ℝ) * 1000 * 2 ^ 80 := by
    unfold chirpBelow at h
    exact_mod_cast of_decide_eq_true h
  have hu := abs_sub_le u ((y : ℝ) / 2 ^ 80) 0
  rw [sub_zero, sub_zero, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 2 ^ 80)] at hu
  norm_num only at hi he hu
  linarith only [hi, he, hu]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
