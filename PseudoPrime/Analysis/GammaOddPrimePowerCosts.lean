/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GeometricEulerPowers
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Geometric series on odd powers -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- On a nonnegative base, an odd natural power at a real Euler exponent
equals the odd geometric term. The squared ratio gives the geometric decay
for the character value minus one, where even powers retain value plus one. -/
theorem gamma_euler_odd_power_eq_geometric {p : ℝ} (hp : 0 ≤ p) (σ : ℝ) (k : ℕ) :
    (p ^ (2 * k + 1)) ^ (-σ) = ((p ^ (-σ)) ^ 2) ^ k * p ^ (-σ) := by
  rw [gamma_euler_power_eq_geometric hp, pow_add, pow_mul, pow_one]

/-- For a base greater than one and positive Euler exponent, the odd-power
node series is summable with squared geometric ratio. This establishes the
convergence needed to evaluate the signed square-part cost. -/
theorem summable_gamma_euler_odd_powers {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ (p ^ (2 * k + 1)) ^ (-σ)) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hr0 := Real.rpow_nonneg hp0 (-σ)
  have hr1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ)
  have h :=
    (summable_geometric_of_lt_one (sq_nonneg (p ^ (-σ)))
          (pow_lt_one₀ hr0 hr1 (by norm_num only : (2 : ℕ) ≠ 0))).mul_right
      (p ^ (-σ))
  exact h.congr (fun k ↦ by rw [gamma_euler_odd_power_eq_geometric hp0])

/-- The odd-power Euler node sums exactly to r/(1-r^2), where r=p^(-sigma).
The squared ratio is below one. This is the signed coefficient formula
used for the character value minus one in the square-part local loss. -/
theorem tsum_gamma_euler_odd_powers {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    (∑' k : ℕ, (p ^ (2 * k + 1)) ^ (-σ)) = p ^ (-σ) / (1 - (p ^ (-σ)) ^ 2) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hr0 := Real.rpow_nonneg hp0 (-σ)
  have hr1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ)
  simp_rw [gamma_euler_odd_power_eq_geometric hp0]
  rw [tsum_mul_right,
    tsum_geometric_of_lt_one (sq_nonneg (p ^ (-σ)))
      (pow_lt_one₀ hr0 hr1 (by norm_num only : (2 : ℕ) ≠ 0))]
  rw [div_eq_mul_inv, mul_comm]

end PseudoPrime.Analysis
