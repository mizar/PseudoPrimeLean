/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSlopePartition

/-! # Reduction to a single nonstationary interval -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The absolute slope of tU/x on (U/2,U] ranges from T to 4T
where t = ρ²U² and T = Uρ². -/
private theorem reciprocal_slope_range {U ρ t x : ℝ} (hu : 0 < U) (ht : t = ρ ^ 2 * U ^ 2)
    (hx : x ∈ Set.Ioc (U / 2) U) : t * U / x ^ 2 ∈ Set.Icc (U * ρ ^ 2) (4 * (U * ρ ^ 2)) := by
  have hp := (half_pos hu).trans hx.1
  rw [Set.mem_Icc, le_div_iff₀ (sq_pos_of_pos hp), div_le_iff₀ (sq_pos_of_pos hp), ht]
  have he := mul_nonneg hu.le (sq_nonneg ρ)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hx.2 2) he]
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hu).le hx.1.le 2) he]

/-- Two positive abscissae up to U give the algebraic counterpart
of the lower bound 2ρ² on the second derivative of tU/x. -/
private theorem reciprocal_slope_gap {U ρ t x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ U)
    (ht : t = ρ ^ 2 * U ^ 2) : 2 * ρ ^ 2 * (y - x) ≤ t * U / x ^ 2 - t * U / y ^ 2 := by
  have hp := hx.trans_le hxy
  have he : 2 * x ^ 2 ≤ (x + y) * y := by
    linarith only [mul_le_mul_of_nonneg_left hxy hx.le, pow_le_pow_left₀ hx.le hxy 2]
  have hh : 2 * x ^ 2 * y ^ 2 ≤ (x + y) * U ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg y),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hy 3) (add_pos hx hp).le]
  rw [div_sub_div _ _ (sq_pos_of_pos hx).ne' (sq_pos_of_pos hp).ne',
    le_div_iff₀ (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hp)), ht]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hxy))]

/-- Below the large-curvature cutoff, the partition estimate gives
the constants 7 and 5 after clearing the positive denominator. -/
private theorem reciprocal_small_cost {ρ U : ℝ} (hr : 0 < ρ) (hu : 0 < U) (hl : ρ ≤ 1 / 7) :
    (3 * (U * ρ ^ 2) + 2) * (2 / ρ + 1) ≤ 7 * (ρ * U) + 5 / ρ := by
  rw [div_add' 2 1 ρ hr.ne', ← mul_div_assoc, add_div' 5 _ ρ hr.ne', div_le_div_iff_of_pos_right hr]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hu.le (sq_nonneg ρ)), hl,
    mul_nonneg hu.le (sq_nonneg ρ)]

/-- A sum on each open slope band away from the integers suffices
for the uniform one-variable input of (E3). At ρ ≥ 1/7 the number
of terms already gives the required bound. -/
theorem reciprocal_of_bands {s : Finset ℕ} {U : ℝ} (hu : 0 < U) (hs : (s.card : ℝ) ≤ U)
    (hi : ∀ m ∈ s, (m : ℝ) ∈ Set.Ioc (U / 2) U)
    (hfar :
      ∀ A ρ : ℝ,
        0 < A →
          0 < ρ →
          ρ < 1 / 7 →
          ∀ k : ℕ,
            ‖∑ m ∈ s with A / (↑(m : ℕ) : ℝ) ^ 2 ∈ Set.Ioo (k + ρ) (k + 1 - ρ),
                  sievePhase 1 (A / m)‖ ≤
              1 / ρ) :
    ReciprocalBound s U := by
  intro t ht
  let ρ := Real.sqrt t / U
  have hr : 0 < ρ := div_pos (Real.sqrt_pos_of_pos ht) hu
  have he : ρ * U = Real.sqrt t := div_mul_cancel₀ _ hu.ne'
  have hh : t = ρ ^ 2 * U ^ 2 := by rw [← mul_pow, he, Real.sq_sqrt ht.le]
  have hf (m : ℕ) (_ : m ∈ s) : ‖sievePhase 1 (t * U / m)‖ = 1 := sieve_phase_unit _
  rw [← he, mul_div_mul_right _ _ hu.ne']
  rcases lt_or_ge ρ (1 / 7) with hl | hl
  · refine le_trans ?_ (reciprocal_small_cost hr hu hl.le)
    exact
      slope_partition s _ (fun m ↦ t * U / (m : ℝ) ^ 2) (mul_nonneg hu.le (sq_nonneg ρ)) hr hf
        (fun m h ↦ reciprocal_slope_range hu hh (hi m h))
        (fun m h n h' hmn ↦
          reciprocal_slope_gap ((half_pos hu).trans (hi m h).1) (Nat.cast_le.mpr hmn) (hi n h').2
            hh)
        (hfar _ _ (mul_pos ht hu) hr hl)
  · apply ((unit_phase_count s _ hf).trans hs).trans
    linarith only [mul_le_mul_of_nonneg_right hl hu.le, div_pos (by norm_num only : (0 : ℝ) < 5) hr]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
