/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaConductorBudget
public import PseudoPrime.AnalyticNumberTheory.Gamma.PrimePowerCosts
public import Mathlib.Data.Nat.PrimeFin

/-! # Arithmetic conductor budget for the joint Gamma local costs -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- For positive conductor q and a subset of its prime factors, actual finite
Euler prime-power losses and ramp costs share the arithmetic budget log q.
The prime-factor subset supplies both primality and the budget, discharging
the abstract budget hypothesis of the joint local comparison. -/
theorem gamma_conductor_joint_cost_le_dual_cap {q : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hS : S ⊆ q.primeFactors) (K : ℕ → Finset ℕ) (Ramp : ℕ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∑ p ∈ S, ((∑ k ∈ K p, gammaResolventMangoldtWeight (p ^ (k + 1))) + Real.log p * Ramp p)) ≤
      μ * Real.log q + ∑ p ∈ S, Real.log p * max (gammaPrimeEulerCost p + Ramp p - μ) 0 := by
  exact
    gamma_primePower_joint_cost_le_dual_cap S K Ramp hμ
      (fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp))
      (Analysis.gamma_conductor_subset_log_budget hq S hS)

end PseudoPrime.AnalyticNumberTheory.Gamma
