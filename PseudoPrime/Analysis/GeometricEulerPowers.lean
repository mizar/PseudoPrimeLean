/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Geometric series for positive powers of a real base -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- On a nonnegative real base, a power of a natural power with real exponent
is the corresponding natural power of the real power. This transfers each
resolvent Euler node at p^k to its geometric ratio without changing signs. -/
theorem gamma_euler_power_eq_geometric {p : ℝ} (hp : 0 ≤ p) (σ : ℝ) (k : ℕ) :
    (p ^ k) ^ (-σ) = (p ^ (-σ)) ^ k := by
  rw [← Real.rpow_natCast_mul hp k (-σ), mul_comm (k : ℝ) (-σ), Real.rpow_mul_natCast hp (-σ) k]

/-- For a base greater than one and positive exponent, the positive-power
Euler node is summable. Its geometric ratio lies in [0,1). This supplies the
absolute convergence required before combining the signed local node costs. -/
theorem summable_gamma_euler_positive_powers {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ (p ^ (k + 1)) ^ (-σ)) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hr0 := Real.rpow_nonneg hp0 (-σ)
  have hr1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ)
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_right (p ^ (-σ))
  exact h.congr (fun k ↦ by rw [gamma_euler_power_eq_geometric hp0, pow_succ])

/-- For a base greater than one and positive exponent, the positive-power
node sums to its geometric ratio divided by one minus that ratio. This exact
formula evaluates each signed Euler contribution to the ramified prime cost. -/
theorem tsum_gamma_euler_positive_powers {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    (∑' k : ℕ, (p ^ (k + 1)) ^ (-σ)) = p ^ (-σ) / (1 - p ^ (-σ)) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hr0 := Real.rpow_nonneg hp0 (-σ)
  have hr1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ)
  simp_rw [gamma_euler_power_eq_geometric hp0]
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
  rw [div_eq_mul_inv, mul_comm]

end PseudoPrime.Analysis
