/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpData
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSharedKernel
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove
import all PseudoPrime.Analysis.RoundedEulerProduct
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Accuracy of the starting amplitudes, rotations and phase residuals -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The component formulas represent the exact complex quotient. -/
private theorem starting_pair_cast (r : ℚ) (z : ℚ × ℚ) :
    Analysis.rationalComplexCast (startingPair r z) =
      2 * (Analysis.rationalComplexCast z / ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I)) := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.div_re, Complex.normSq_apply]
    simp only [Analysis.rationalComplexCast, startingPair, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ratCast_im, Complex.ratCast_re,
      Complex.re_ofNat, Complex.im_ofNat, neg_zero, zero_add, add_zero, zero_mul, sub_zero]
    ring
  · rw [Complex.mul_im, Complex.div_im, Complex.normSq_apply]
    simp only [Analysis.rationalComplexCast, startingPair, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_sub, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ratCast_im,
      Complex.ratCast_re, Complex.re_ofNat, Complex.im_ofNat, neg_zero, zero_add, add_zero,
      zero_mul]
    ring

/-- The critical-line division cannot increase errors for ordinates
at least fourteen, even after multiplying the quotient by two. -/
private theorem starting_pair_le {r : ℚ} (hr : 14 ≤ (r : ℝ)) (z : ℚ × ℚ) (x : ℂ) :
    ‖Analysis.rationalComplexCast (startingPair r z) -
          2 * (x / ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I))‖ ≤
      ‖Analysis.rationalComplexCast z - x‖ := by
  have hd := phase_den_le (r : ℝ)
  rw [Complex.ofReal_ratCast] at hd
  have hp := (by linarith only [hr] : 2 ≤ (r : ℝ)).trans hd
  rw [starting_pair_cast, ← mul_sub, ← sub_div, norm_mul, Complex.norm_ofNat, norm_div, ←
    mul_div_assoc, div_le_iff₀ (two_pos.trans_le hp), mul_comm 2]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

/-- The shared phase and quadratic chirp combine into one exponential
before applying the critical-line denominator. -/
private theorem starting_angle_eq (r a h : ℚ) (f : Fin 4096) :
    2 * phaseWave r ((a : ℝ) + 2048 * h) * meshChirp f.val =
      2 *
        (Complex.exp
            (↑((r : ℝ) * (a + 2048 * (h : ℝ)) + Real.pi * ((f.val : ℝ) ^ 2 / 4096) : ℝ) *
              Complex.I) /
          ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I)) := by
  rw [phaseWave, chirp_angle_eq, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_ratCast]
  ring

/-- Checking the first amplitude with its quadratic angle already
included gives the one-unit initial error required for a band. -/
theorem starting_check_sound {r a h : ℚ} {p : ChirpColumn} (hr : 14 ≤ (r : ℝ))
    (hs : startingCheck r a h p = true) :
    ‖chirpDecode p.start - 2 * phaseWave r ((a : ℝ) + 2048 * h) * meshChirp p.freq.val‖ ≤
      1 / 2 ^ 80 := by
  let v := startingAngle r a h p.freq
  let x := (r : ℝ) * (a + 2048 * (h : ℝ)) + Real.pi * ((p.freq.val : ℝ) ^ 2 / 4096)
  have hv : |(v : ℝ) - x| ≤ 1 / 10 ^ 40 := by
    simp only [v, x, startingAngle, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_pow, Rat.cast_natCast, add_sub_add_left_eq_sub]
    exact chirp_pi_error (chirp_factor_bound p.freq)
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  have he := short_check_sound ha
  rw [norm_sub_rev] at he
  rw [starting_angle_eq]
  have hm :=
    (starting_pair_le hr (shortExp (phaseIndexShort v)) (Complex.exp (↑x * Complex.I))).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add he ((phase_character_le _ _).trans hv)))
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (binary_close_sound hb) hm).trans (by norm_num only))

/-- A rational residual is checked directly, without any exponential.
The absolute error of pi is multiplied by at most 4095. -/
theorem residual_check_sound (r h : ℚ) (p : ChirpColumn)
    (hs : binaryClose (0, p.delta) (0, 2048 * r * h - chirpPi * p.freq.val) = true) :
    ‖chirpDecode (0, p.delta) - chirpResidual r h p.freq‖ ≤ 1 / 2 ^ 80 := by
  have hf : |(p.freq.val : ℝ)| ≤ 4096 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast p.freq.isLt.le
  have hp := chirp_pi_error hf
  refine
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (binary_close_sound hs) (le_trans ?_ hp)).trans (by norm_num only))
  have he (v : ℚ) : Analysis.rationalComplexCast (0, v) = v * Complex.I := by
    apply Complex.ext <;>
      simp only [Analysis.rationalComplexCast, Rat.cast_zero, Complex.mul_I_re, Complex.mul_I_im,
        Complex.ratCast_im, Complex.ratCast_re, neg_zero]
  rw [he, chirpResidual, ← sub_mul, norm_mul, Complex.norm_I, mul_one]
  rw [← Complex.ofReal_ratCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_natCast, sub_sub_sub_cancel_left, ←
    Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- The kernel check can be reused across all bands. The remaining
tests check the rational data of each column once, at the first origin. -/
theorem chirp_seeds_of_checks {m : ℕ} {r : Fin m → ℚ} {a h : ℚ} {p : Fin m → ChirpColumn}
    {q : Fin m → ℤ × ℤ} {c d : Fin 4096 → ℤ} (hr : ∀ i, 14 ≤ (r i : ℝ))
    (hk : inverseKernelCheck c d = true) (hs : ∀ i, seedColumnCheck (r i) a h (p i) (q i) = true) :
    ChirpSeeds (fun i ↦ (r i : ℝ)) a h p q c d := by
  simp only [seedColumnCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  refine
    ⟨inverse_kernel_sound hk, fun i ↦ (hs i).1.1.1, fun i ↦ residual_check_sound _ _ _ (hs i).1.1.2,
      fun i ↦ starting_check_sound (hr i) (hs i).1.2, fun i ↦ ?_⟩
  simpa only [Rat.cast_mul, Rat.cast_ofNat] using short_rotation_sound (hs i).2

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
