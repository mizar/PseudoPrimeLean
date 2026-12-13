/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExplicitLogSqrtAbsorption

/-! # Reciprocal, geometric and ramp estimates at large primes -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- At an input at least one and an exponent at least one, a signed Euler
term is bounded by its positive coefficient times the reciprocal input.
Negative coefficients contribute nonpositively. This keeps their omission
explicit when constructing the large-prime upper envelope. -/
theorem gamma_signed_power_le_positive_reciprocal {u a b : ℝ} (hu : 1 ≤ u) (ha : 1 ≤ a) :
    b * u ^ (-a) ≤ max b 0 * u⁻¹ := by
  have hr : u ^ (-a) ≤ u⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg ha)
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb]
    exact mul_le_mul_of_nonneg_left hr hb
  · rw [max_eq_right (le_of_not_ge hb), zero_mul]
    exact
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (Real.rpow_nonneg (zero_le_one.trans hu) _)

/-- A finite signed family with exponents at least one is bounded by its
positive coefficient mass times the reciprocal input. Apply the pointwise
signed bound and add the inequalities. This is the finite-list envelope
underlying both ordinary and odd prime-power costs. -/
theorem gamma_signed_list_le_positive_reciprocal (l : List (ℚ × ℚ)) {u : ℝ} (hu : 1 ≤ u)
    (ha : ∀ ab ∈ l, (1 : ℝ) ≤ 1 / 2 + (ab.1 : ℝ)) :
    (l.map (fun ab ↦ (ab.2 : ℝ) * u ^ (-(1 / 2 + (ab.1 : ℝ))))).sum ≤
      (l.map (fun ab ↦ max (ab.2 : ℝ) 0)).sum * u⁻¹ := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul, le_refl]
  | cons ab l
    ih =>
    have hhead :=
      gamma_signed_power_le_positive_reciprocal hu (ha ab (List.mem_cons_self)) (b := (ab.2 : ℝ))
    have htail := ih (fun cd hcd ↦ ha cd (List.mem_cons_of_mem ab hcd))
    simpa only [List.map_cons, List.sum_cons, add_mul] using add_le_add hhead htail

/-- The reciprocal odd-power geometric ratio equals the reciprocal of
p minus its reciprocal for p greater than one. Factor the denominator
and cancel the nonzero reciprocal. This converts the series bound to
the form used for large-prime numerical certificates. -/
theorem gamma_reciprocal_odd_geometric_eq {p : ℝ} (hp : 1 < p) :
    p ^ (-1 : ℝ) / (1 - (p ^ (-1 : ℝ)) ^ 2) = 1 / (p - p⁻¹) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have he : 1 - (p⁻¹) ^ 2 = p⁻¹ * (p - p⁻¹) := by rw [mul_sub, inv_mul_cancel₀ hp0, pow_two]
  rw [Real.rpow_neg_one, he, mul_comm p⁻¹ (p - p⁻¹)]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ) (p - p⁻¹) (inv_ne_zero hp0)

/-- For every scale at least 10000, the cutoff logarithm plus one divided
by the square root is at most 23/100. Bound log x through the square root
of sqrt x and use the threshold for both square roots. This is a uniform
scale certificate, not an evaluation at one endpoint. -/
theorem gamma_large_scale_ramp_bound {x : ℝ} (hx : 10000 ≤ x) :
    (Real.log ((99 / 40 : ℝ) * x) + 1) / Real.sqrt x ≤ (23 / 100 : ℝ) := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht : (100 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num only) hx0.le).mpr
      (by
        norm_num only; exact hx)
  have ht0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs : (10 : ℝ) ≤ Real.sqrt (Real.sqrt x) :=
    (Real.le_sqrt (by norm_num only) ht0.le).mpr
      (by
        norm_num only; exact ht)
  have hsq := Real.sq_sqrt ht0.le
  have hb : 2 * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x / 5 := by nlinarith only [hs, hsq]
  have hl := log_le_sqrt_of_pos ht0
  have he := Real.log_sqrt hx0.le
  have hc : Real.log (99 / 40 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 99 / 40)
    linarith only [h]
  rw [Real.log_mul (by norm_num only : (99 / 40 : ℝ) ≠ 0) hx0.ne']
  apply (div_le_iff₀ ht0).mpr
  nlinarith only [hl, he, hc, hb, ht]

end PseudoPrime.Analysis
