/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaVerticalCorrection
public import PseudoPrime.Analysis.TriangularDigammaCorrection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrated positive digamma correction for a triangular kernel

The real-axis digamma baseline is retained for later signed Gamma bounds.
The normalized positive vertical correction is at most nine.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- For nonzero a and positive b, the normalized integrated vertical digamma
correction is at most half the shifted inverse-square sum. Its terms have
summable integrated norms, so interchange the Euler series and integral.
This keeps the real-axis baseline available for a signed Gamma-factor estimate. -/
theorem triangular_digamma_correction_integral_le_series {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    (∫ t : ℝ,
          (1 / 2 : ℝ) *
            ((Complex.digamma ((b : ℂ) + Complex.I * (t / 2))).re - (Complex.digamma (b : ℂ)).re) *
            ‖Analysis.triangularMellinFunction a (Complex.I * t)‖) /
        (2 * Real.pi) ≤
      (1 / 2 : ℝ) * (∑' n : ℕ, ((b + n) ^ 2)⁻¹) := by
  let F := fun n : ℕ ↦ fun t : ℝ ↦
    (1 / 2 : ℝ) * ((t / 2) ^ 2 / ((b + n) * ((b + n) ^ 2 + (t / 2) ^ 2))) *
      ‖Analysis.triangularMellinFunction a (Complex.I * t)‖
  have hp (n : ℕ) : 0 < b + n := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg n)
  have hF0 (n : ℕ) (t : ℝ) : 0 ≤ F n t := by
    exact
      mul_nonneg
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)
          (div_nonneg (sq_nonneg _)
            (mul_nonneg (hp n).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
        (norm_nonneg _)
  have hf (n : ℕ) : MeasureTheory.Integrable (F n) :=
    (Analysis.triangular_digamma_integrable_and_bound ha (hp n)).1
  have hbound (n : ℕ) : (∫ t : ℝ, F n t) ≤ Real.pi * ((b + n) ^ 2)⁻¹ :=
    (Analysis.triangular_digamma_integrable_and_bound ha (hp n)).2
  have heNorm (n : ℕ) : (∫ t : ℝ, ‖F n t‖) = ∫ t : ℝ, F n t :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun t ↦ Real.norm_of_nonneg (hF0 n t)))
  have hs := (Analysis.summable_shifted_inverse_squares hb).mul_left Real.pi
  have hsNorm : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) :=
    hs.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg (fun t ↦ norm_nonneg _))
      (fun n ↦ by
        rw [heNorm]; exact hbound n)
  have hsInt : Summable (fun n : ℕ ↦ ∫ t : ℝ, F n t) :=
    hs.of_nonneg_of_le (fun n ↦ MeasureTheory.integral_nonneg (hF0 n)) hbound
  have hsum := Summable.tsum_le_tsum hbound hsInt hs
  rw [tsum_mul_left] at hsum
  have he := MeasureTheory.integral_tsum_of_summable_integral_norm hf hsNorm
  have hpoint (t : ℝ) :
    (∑' n : ℕ, F n t) =
      (1 / 2 : ℝ) *
        ((Complex.digamma ((b : ℂ) + Complex.I * (t / 2))).re - (Complex.digamma (b : ℂ)).re) *
        ‖Analysis.triangularMellinFunction a (Complex.I * t)‖ := by
    dsimp only [F]
    rw [tsum_mul_right, tsum_mul_left, ← digamma_vertical_re_sub_eq_tsum hb]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)] at he
  rw [he] at hsum
  apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  nlinarith only [hsum]

/-- For nonzero triangular parameter and Gamma argument b at least one quarter,
the normalized positive vertical digamma correction is at most nine.
Apply the series-integral bound and the uniform inverse-square sum estimate.
This bounds the correction alone; the real-axis Gamma baseline is not discarded. -/
theorem triangular_digamma_correction_integral_le_nine {a b : ℝ} (ha : a ≠ 0)
    (hb : (1 / 4 : ℝ) ≤ b) :
    (∫ t : ℝ,
          (1 / 2 : ℝ) *
            ((Complex.digamma ((b : ℂ) + Complex.I * (t / 2))).re - (Complex.digamma (b : ℂ)).re) *
            ‖Analysis.triangularMellinFunction a (Complex.I * t)‖) /
        (2 * Real.pi) ≤
      9 := by
  have hp : 0 < b := lt_of_lt_of_le (by norm_num only) hb
  have hg := triangular_digamma_correction_integral_le_series ha hp
  have hbnd := Analysis.shifted_inverse_square_sum_le_eighteen hb
  linarith only [hg, hbnd]

end PseudoPrime.AnalyticNumberTheory.Gamma
