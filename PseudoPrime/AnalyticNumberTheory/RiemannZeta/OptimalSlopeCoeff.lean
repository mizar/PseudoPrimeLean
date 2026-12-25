/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReciprocalBands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Endpoint coefficients for monotone phase differences -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On the interior of a period the sine stays at least 2ρ.
Reflect the upper half before applying the chord bound. -/
theorem slope_sin_lower {ρ x : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ)) :
    2 * ρ ≤ Real.sin (Real.pi * x) := by
  have h (y : ℝ) (hy : ρ ≤ y) (hu : y ≤ 1 / 2) : 2 * ρ ≤ Real.sin (Real.pi * y) := by
    have he :=
      Real.mul_le_sin (mul_pos Real.pi_pos (hr.trans_le hy)).le
        (by linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le])
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at he
    linarith only [hy, he]
  rcases le_total x (1 / 2) with hl | hl
  · exact h x hx.1 hl
  · have he := h (1 - x) (by linarith only [hx.2]) (by linarith only [hl])
    rw [mul_sub, mul_one, Real.sin_pi_sub] at he
    exact he

/-- Half the cotangent of πx is the negative imaginary part of
the coefficient multiplying a successive phase difference. -/
@[expose]
noncomputable def slopeCot (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2

/-- At arguments in [ρ,1-ρ], the cotangent decreases. The sine
subtraction identity avoids differentiation of a quotient. -/
theorem slope_cot_anti {ρ x y : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ))
    (hy : y ∈ Set.Icc ρ (1 - ρ)) (he : x ≤ y) : slopeCot y ≤ slopeCot x := by
  have hp := mul_pos two_pos hr
  have ht :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left he Real.pi_pos.le))
      (by
        linarith only [mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le,
          mul_pos Real.pi_pos (hr.trans_le hx.1), mul_pos Real.pi_pos hr])
  rw [Real.sin_sub] at ht
  unfold slopeCot
  rw [div_le_div_iff_of_pos_right two_pos,
    div_le_div_iff₀ (hp.trans_le (slope_sin_lower hr hy)) (hp.trans_le (slope_sin_lower hr hx))]
  linarith only [ht]

/-- For the negative phase increment -x the summation coefficient
is 1/2 minus i times half the cotangent. Its real part is constant. -/
@[expose]
noncomputable def slopeCoeff (x : ℝ) : ℂ :=
  1 / 2 - (slopeCot x : ℂ) * Complex.I

/-- Multiply the coefficient by the sine to obtain a unit phase
rotated by -i. This gives both the endpoint norm and the telescoping law. -/
theorem slope_coeff_mul {ρ x : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ)) :
    slopeCoeff x * ↑(2 * Real.sin (Real.pi * x)) =
      Complex.exp (↑(Real.pi * x) * Complex.I) * (-Complex.I) := by
  have hp := (mul_pos two_pos hr).trans_le (slope_sin_lower hr hx)
  have he : slopeCot x * Real.sin (Real.pi * x) = Real.cos (Real.pi * x) / 2 := by
    unfold slopeCot
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp.ne']
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, slopeCoeff,
    Complex.ofReal_mul 2, Complex.ofReal_ofNat]
  have ht := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at ht
  linear_combination -2 * Complex.I * ht + (Real.sin (Real.pi * x) : ℂ) * Complex.I_sq

/-- The coefficient times the negative phase equals the coefficient
minus one, giving the exact first difference identity on a good band. -/
theorem slope_coeff_phase {ρ x : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ)) :
    slopeCoeff x * sievePhase 1 (-x) = slopeCoeff x - 1 := by
  have hp := (mul_pos two_pos hr).trans_le (slope_sin_lower hr hx)
  have hn := Complex.ofReal_ne_zero.mpr (mul_pos two_pos hp).ne'
  apply mul_right_cancel₀ hn
  rw [mul_right_comm, sub_mul, slope_coeff_mul hr hx, one_mul, mul_right_comm, sievePhase,
    Int.cast_one, mul_one, ← Complex.exp_add]
  rw [show
      (↑(Real.pi * x) : ℂ) * Complex.I + 2 * Real.pi * Complex.I * ↑(-x) =
        -(↑(Real.pi * x) : ℂ) * Complex.I
      by
      rw [Complex.ofReal_mul, Complex.ofReal_neg]; ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.exp_mul_I, Complex.ofReal_mul 2,
    Complex.ofReal_ofNat, Complex.ofReal_sin]
  linear_combination 2 * Complex.sin (↑(Real.pi * x)) * Complex.I_sq

/-- Each endpoint and the magnitude of each half cotangent cost
at most 1/(4ρ). Use the norm of the rotated phase and the sine bound. -/
theorem slope_coeff_bounds {ρ x : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ)) :
    ‖slopeCoeff x‖ ≤ 1 / (4 * ρ) ∧
      ‖1 - slopeCoeff x‖ ≤ 1 / (4 * ρ) ∧ |slopeCot x| ≤ 1 / (4 * ρ) := by
  have he := congrArg (fun z : ℂ ↦ ‖z‖) (slope_coeff_mul hr hx)
  have hp := (mul_pos two_pos hr).trans_le (slope_sin_lower hr hx)
  rw [norm_mul, Complex.norm_of_nonneg (mul_pos two_pos hp).le, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_I, mul_one] at he
  have hc : ‖slopeCoeff x‖ ≤ 1 / (4 * ρ) := by
    rw [le_div_iff₀ (mul_pos (by norm_num only) hr)]
    exact
      (mul_le_mul_of_nonneg_left
            (by linarith only [slope_sin_lower hr hx] : 4 * ρ ≤ 2 * Real.sin (Real.pi * x))
            (norm_nonneg _)).trans
        he.le
  refine ⟨hc, ?_, ?_⟩
  · rw [norm_sub_rev, ← slope_coeff_phase hr hx, norm_mul, sieve_phase_unit, mul_one]
    exact hc
  · have h := (Complex.abs_im_le_norm (slopeCoeff x)).trans hc
    simp only [slopeCoeff, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_sub, abs_neg] at h
    exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
