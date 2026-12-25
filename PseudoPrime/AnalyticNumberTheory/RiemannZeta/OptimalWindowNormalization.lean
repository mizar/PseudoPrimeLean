/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSignedCost

/-! # From the moving square root to the fixed window normalization -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The established Lee–Nosal branch bounds the moving discrepancy
by the square of the log height throughout the enlarged window. -/
private theorem moving_error_le (hRH : RiemannHypothesis) {t : ℝ} (ht : 41 ≤ t) :
    |movingError t| ≤ t ^ 2 := by
  have ha : 101 ≤ Real.exp t := by
    have h :=
      Real.exp_le_exp.mpr
        (show (↑(5 : ℕ) : ℝ) * 1 ≤ t by
          norm_num only [Nat.cast_ofNat]; linarith only [ht])
    rw [Real.exp_natCast_mul] at h
    exact
      le_trans (by norm_num only : (101 : ℝ) ≤ 2.7 ^ 5)
        ((pow_le_pow_left₀ (by norm_num only)
              (by linarith only [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 5).trans
          h)
  have h := psi_optimal_of_RH hRH ha
  rw [Real.log_exp, leeNosalPsiLog] at h
  rw [movingError, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, Real.exp_half, ←
    div_eq_mul_inv]
  apply h.trans
  apply (sub_le_self _ (by linarith only [psiOptimalMargin_bounds.1])).trans
  rw [div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)]
  have hp : 1 ≤ t := by linarith only [ht]
  linarith only [mul_nonneg (zero_le_one.trans hp) (Real.log_nonneg hp), sq_nonneg t,
    mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sq_nonneg t)]

/-- The cubic exponential comparison keeps H times the square of
the central height below 1/12000, even at the left endpoint. -/
theorem window_cubic_cost {x K : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : 0.38 ≤ K) :
    Real.log x / (2 * Real.pi * K) / Real.sqrt x * Real.log x ^ 2 ≤ 1 / 12000 := by
  have h := window_cubic_lower hx hl
  have hw := window_width_le (by linarith only [hl] : 0 ≤ Real.log x) hk
  have hu : Real.log x / (2 * Real.pi * K) ≤ Real.log x := by linarith only [hw, hl]
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos_of_pos hx)]
  linarith only [h, mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.log x))]

/-- At log displacement z, changing the denominator multiplies
the normalized discrepancy by exp(z/2). -/
private theorem window_error_eq {x : ℝ} (hx : 0 < x) (W σ r : ℝ) :
    let z := σ * (W / Real.sqrt x) * r
    windowError x W σ r = σ * movingError (Real.log x + z) * Real.exp (z / 2) := by
  intro z
  have h : Real.exp (-((Real.log x + z) / 2)) * Real.exp (z / 2) = (Real.sqrt x)⁻¹ := by
    rw [← Real.exp_add, show -((Real.log x + z) / 2) + z / 2 = -(Real.log x / 2) by ring,
      Real.exp_neg, Real.exp_half, Real.exp_log hx]
  rw [windowError, windowPoint, movingError, Real.exp_add (Real.log x) z, Real.exp_log hx,
    mul_assoc σ _ (Real.exp (z / 2)), mul_assoc _ _ (Real.exp (z / 2)), h, div_eq_mul_inv,
    mul_assoc σ _ (Real.sqrt x)⁻¹]

/-- The support and the unit sign put the logarithmic displacement
in the symmetric interval of radius twice the scale. -/
theorem window_shift_abs {σ H r : ℝ} (hs : σ = 1 ∨ σ = -1) (hh : 0 ≤ H)
    (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) : |σ * H * r| ≤ 2 * H := by
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  rw [abs_mul, abs_mul, ha, one_mul, abs_of_nonneg hh, mul_comm H]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith only [hr.1, hr.2])) hh

/-- For a half shift of size at most H ≤ 1, the quadratic Taylor
remainder gives a multiplicative error of at most twice H. -/
private theorem window_exp_error {z H : ℝ} (hz : |z| ≤ 2 * H) (hu : H ≤ 1) :
    |Real.exp (z / 2) - 1| ≤ 2 * H := by
  have ha : |z / 2| ≤ H := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith only [hz]
  have he := Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
  have hq := mul_le_mul_of_nonneg_left (ha.trans hu) (abs_nonneg (z / 2))
  rw [← sq, sq_abs] at hq
  have ht := abs_sub_le (Real.exp (z / 2) - 1) (z / 2) 0
  rw [sub_zero, sub_zero] at ht
  linarith only [ht, ha, he, hq]

/-- At any supported shift the fixed denominator changes the signed
moving error by at most 0.001. This is charged once before averaging. -/
theorem window_normalization (hRH : RiemannHypothesis) {x W σ r : ℝ} (hx : 0 < x)
    (hl : 43 ≤ Real.log x) (hh : W / Real.sqrt x ∈ Set.Ioc (0 : ℝ) 1)
    (hm : W / Real.sqrt x * Real.log x ^ 2 ≤ 1 / 12000) (hs : σ = 1 ∨ σ = -1)
    (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) :
    windowError x W σ r ≤ σ * movingError (Real.log x + σ * (W / Real.sqrt x) * r) + 0.001 := by
  let z := σ * (W / Real.sqrt x) * r
  have hz : |z| ≤ 2 * (W / Real.sqrt x) := window_shift_abs hs hh.1.le hr
  have ht : 41 ≤ Real.log x + z := by linarith only [(abs_le.mp hz).1, hl, hh.2]
  have hu : Real.log x + z ≤ 2 * Real.log x := by linarith only [(abs_le.mp hz).2, hl, hh.2]
  have he := (moving_error_le hRH ht).trans (pow_le_pow_left₀ (by linarith only [ht]) hu 2)
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have hd := mul_le_mul he (window_exp_error hz hh.2) (abs_nonneg _) (sq_nonneg _)
  rw [window_error_eq hx, ← sub_le_iff_le_add', ← mul_sub_one]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, ha, one_mul]
  exact hd.trans (by linarith only [hm])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
