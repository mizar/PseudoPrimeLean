/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogRightZeros

/-! # Power-weighted right-strip regularized zero bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- For a nonprincipal character, scale at least two, and real part in the right
half-strip, the regularized norm is at most `(8+4 log 2)` times its divisor-weighted
power term. Since `x^Re(rho) >= 1`, the same power weight absorbs the genus
correction. This avoids a second unweighted family-mass error. -/
theorem regularizedHalfTerm_right_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hlo : 1 / 2 ≤ ρ.re) (hhi : ρ.re ≤ 1) :
    ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      (8 + 4 * Real.log 2) *
        ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
          (x ^ ρ.re / (1 + ρ.im ^ 2))) := by
  have hAn : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (χ.differentiable_completedLFunction hne).analyticAt z
  have hD : (0 : ℝ) ≤ MeromorphicOn.divisor χ.completedLFunction Set.univ ρ := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAn ρ
  have hpow : 1 ≤ x ^ ρ.re := Real.one_le_rpow (by linarith only [hx]) (by linarith only [hlo])
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have hcoeff : 8 * x ^ ρ.re + 4 * Real.log 2 ≤ (8 + 4 * Real.log 2) * x ^ ρ.re := by
    nlinarith only [mul_nonneg hlog (sub_nonneg.mpr hpow)]
  calc
    _ ≤
        (8 * x ^ ρ.re + 4 * Real.log 2) *
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) /
          (1 + ρ.im ^ 2) :=
      norm_regularHalfTerm_le_right_re hne hx hlo hhi
    _ ≤
        ((8 + 4 * Real.log 2) * x ^ ρ.re) *
            (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) /
          (1 + ρ.im ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hD)
        (add_nonneg zero_le_one (sq_nonneg ρ.im))
    _ = _ := by ring

/-- In the right half-strip, the regularized term is bounded by 24 times
the divisor-weighted power divided by the norm of the zero. This lets an
inverse-norm density estimate control the regularized explicit formula. -/
theorem regularizedHalfTerm_inv_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hlo : 1 / 2 ≤ ρ.re) (hhi : ρ.re ≤ 1) :
    ‖regularizedLogHalfZeroTerm χ x ρ‖ ≤
      24 * ((MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) * (x ^ ρ.re / ‖ρ‖)) := by
  let D : ℝ := MeromorphicOn.divisor χ.completedLFunction Set.univ ρ
  have hD : 0 ≤ D := by
    dsimp only [D]
    rw [completed_divisor_eq_orderNat hne, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hn := Complex.norm_le_abs_re_add_abs_im ρ
  rw [abs_of_nonneg (by linarith only [hlo] : 0 ≤ ρ.re)] at hn
  have hnorm : ‖ρ‖ ≤ 2 * (1 + ρ.im ^ 2) := by
    nlinarith only [hn, hhi, sq_nonneg (|ρ.im| - 1), sq_abs ρ.im, sq_nonneg ρ.im]
  have hpos : 0 < ‖ρ‖ :=
    (by norm_num only : (0 : ℝ) < 1 / 2).trans_le (hlo.trans (Complex.re_le_norm _))
  have hcoeff : 8 + 4 * Real.log 2 ≤ 12 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have hxpow := Real.rpow_nonneg (by linarith only [hx] : 0 ≤ x) ρ.re
  have hden : 0 < 1 + ρ.im ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hweight : x ^ ρ.re / (1 + ρ.im ^ 2) ≤ 2 * (x ^ ρ.re / ‖ρ‖) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hden hpos]
    exact (mul_le_mul_of_nonneg_left hnorm hxpow).trans_eq (by ring)
  calc
    _ ≤ (8 + 4 * Real.log 2) * (D * (x ^ ρ.re / (1 + ρ.im ^ 2))) :=
      regularizedHalfTerm_right_bound hne hx hlo hhi
    _ ≤ 12 * (D * (x ^ ρ.re / (1 + ρ.im ^ 2))) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hD (div_nonneg hxpow hden.le))
    _ ≤ 12 * (D * (2 * (x ^ ρ.re / ‖ρ‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight hD) (by norm_num only)
    _ = _ := by ring

/-- A completed zero in a rectangle from real threshold at most one to real part
one has its real part between those endpoints. Extract the rectangle coordinates.
This provides the pointwise hypotheses for right-strip kernel estimates. -/
theorem rectangleZero_halfStrip_re_bounds {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {σ : ℝ} (hσ : σ ≤ 1) (H : ℕ) {ρ : ℂ}
    (hρ :
      ρ ∈
        completedZerosInRectangle χ hne ((σ : ℂ) - (H : ℝ) * Complex.I)
          ((1 : ℂ) + (H : ℝ) * Complex.I)) :
    σ ≤ ρ.re ∧ ρ.re ≤ 1 := by
  have hb := (mem_completedZerosInRectangle_iff.mp hρ).1
  rw [completedRectangleBox, Rectangle.rectangleClosedBox, Complex.mem_reProdIm] at hb
  have hre := hb.1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, Complex.add_re, add_zero, Complex.one_re] at hre
  rwa [Set.uIcc_of_le hσ] at hre

/-- For a nonprincipal character, scale at least two, and a rectangular threshold
between one half and one, the finite regularized norm sum is bounded by its actual
divisor-weighted power sum times `8+4 log 2`. Sum the pointwise estimate after
extracting real-part bounds. This connects regularized kernels to weighted density. -/
theorem regularizedHalfTerm_rectangle_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x σ : ℝ} (hx : 2 ≤ x) (hσlo : 1 / 2 ≤ σ) (hσhi : σ ≤ 1) (H : ℕ) :
    (∑
        ρ ∈
          completedZerosInRectangle χ hne ((σ : ℂ) - (H : ℝ) * Complex.I)
            ((1 : ℂ) + (H : ℝ) * Complex.I),
        ‖regularizedLogHalfZeroTerm χ x ρ‖) ≤
      (8 + 4 * Real.log 2) *
        ∑
          ρ ∈
            completedZerosInRectangle χ hne ((σ : ℂ) - (H : ℝ) * Complex.I)
              ((1 : ℂ) + (H : ℝ) * Complex.I),
          (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
            (x ^ ρ.re / (1 + ρ.im ^ 2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  have hre := rectangleZero_halfStrip_re_bounds hne hσhi H hρ
  exact regularizedHalfTerm_right_bound hne hx (hσlo.trans hre.1) hre.2

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
