/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseSeed
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpMultiply
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.MeshChirp
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError
import all PseudoPrime.Analysis.RoundedEulerProduct
import PseudoPrime.Analysis.PiFiftyInternal
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove

/-! # Rational error checks for binary phase data -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A proposed binary pair must lie within four fifths of one binary
unit of the rational target. Squared distances avoid square roots. -/
def binaryClose (p : ℤ × ℤ) (z : ℚ × ℚ) : Bool :=
  decide
    (((p.1 : ℚ) / 2 ^ 80 - z.1) ^ 2 + ((p.2 : ℚ) / 2 ^ 80 - z.2) ^ 2 ≤ (4 / (5 * 2 ^ 80) : ℚ) ^ 2)

/-- The rational test gives the complex norm bound, with the remaining
fifth of a unit reserved for the transcendental calculation. -/
theorem binary_close_sound {p : ℤ × ℤ} {z : ℚ × ℚ} (h : binaryClose p z = true) :
    ‖chirpDecode p - Analysis.rationalComplexCast z‖ ≤ 4 / (5 * 2 ^ 80) := by
  unfold binaryClose at h
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
  simp only [Rat.cast_add, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_ofNat, Rat.cast_mul, pow_two] at ht
  apply le_of_sq_le_sq _ (by norm_num only)
  rw [Complex.sq_norm, Complex.normSq_apply, chirpDecode, chirpValue, ← Complex.ofReal_ofNat 2, ←
    Complex.ofReal_pow]
  simpa only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.intCast_re,
    Complex.intCast_im, neg_zero, add_zero, zero_add, Analysis.rationalComplexCast, pow_two] using
    ht

/-- The fixed rational approximation to pi uses the lower endpoint
of the fifty-decimal enclosure. -/
def chirpPi : ℚ :=
  314159265358979323846264338327950288419716939937510 / 10 ^ 50

/-- A frequency or quadratic coefficient of magnitude at most 4096
amplifies the error in pi to less than ten to the minus forty. -/
theorem chirp_pi_error {x : ℝ} (hx : |x| ≤ 4096) :
    |(chirpPi : ℝ) * x - Real.pi * x| ≤ 1 / 10 ^ 40 := by
  have hp : |(chirpPi : ℝ) - Real.pi| ≤ 1 / 10 ^ 50 := by
    rw [chirpPi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    exact
      abs_le.mpr
        ⟨by linarith only [Analysis.pi_upper_fifty], by linarith only [Analysis.pi_lower_fifty]⟩
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul hp hx (abs_nonneg _) (by norm_num only)).trans (by norm_num only)

/-- Check a rounded complex exponential at a rational argument within
the certified Taylor range. -/
def binaryExpCheck (p : ℤ × ℤ) (v : ℚ) : Bool :=
  decide (|v| ≤ 13000000) && binaryClose p (phaseSeedExp v)

/-- A rational argument error of at most ten to the minus forty leaves
the full error within one binary unit after rounding. -/
theorem binary_exp_sound {p : ℤ × ℤ} {v : ℚ} {x : ℝ} (h : binaryExpCheck p v = true)
    (hv : |(v : ℝ) - x| ≤ 1 / 10 ^ 40) :
    ‖chirpDecode p - Complex.exp (↑x * Complex.I)‖ ≤ 1 / 2 ^ 80 := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ha)
  rw [Rat.cast_abs, Rat.cast_ofNat] at ht
  have he := phase_seed_exp_le v ht
  rw [norm_sub_rev] at he
  refine
    (norm_sub_le_norm_sub_add_norm_sub _ (Analysis.rationalComplexCast (phaseSeedExp v)) _).trans
      ((add_le_add (binary_close_sound hb)
            ((norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (↑(v : ℝ) * Complex.I)) _).trans
              (add_le_add he ((phase_character_le _ _).trans hv)))).trans
        ?_)
  norm_num only

/-- The quadratic frequency factor is bounded by the transform size. -/
theorem chirp_factor_bound (f : Fin 4096) : |(f.val : ℝ) ^ 2 / 4096| ≤ 4096 := by
  have h : (f.val : ℝ) ≤ 4096 := by exact_mod_cast f.isLt.le
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num only))]
  exact (div_le_div_of_nonneg_right hs (by norm_num only : (0 : ℝ) ≤ 4096)).trans (by norm_num only)

/-- The real angle giving the positive quadratic factor. -/
theorem chirp_angle_eq (f : Fin 4096) :
    meshChirp f.val = Complex.exp (↑(Real.pi * ((f.val : ℝ) ^ 2 / 4096) : ℝ) * Complex.I) := by
  rw [meshChirp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Int.cast_natCast, mul_div_assoc]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
