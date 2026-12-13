/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaSquareConductorGap
public import PseudoPrime.AnalyticNumberTheory.Gamma.RampPrimeCosts

/-! # Square-part prime costs and the ambient conductor gap -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- If the combined square-prime allowance is at most 2M at every omitted
prime, the actual Euler and ramp losses are absorbed by the change from
M log f to M log(4n). The arithmetic gap is proved from n=d*m^2, d|f and f<=4d.
The explicit per-prime numerical bound remains a separate required input. -/
theorem gamma_square_cost_le_conductor_gap {n d m f : ℕ} (hn : n = d * m ^ 2) (hd : 0 < d)
    (hm : 0 < m) (hf : 0 < f) (hdf : d ∣ f) (hfd : f ≤ 4 * d) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (homit : ∀ p ∈ S, ¬p ∣ f) (χ : DirichletCharacter ℂ f)
    (hχ : ∀ p ∈ S, χ p = -1) (K : ℕ → Finset ℕ) {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M)
    (hcost : ∀ p ∈ S, gammaSquareCombinedCost p x ≤ 2 * M) :
    M * Real.log f +
        (∑ p ∈ S,
          ((∑ k ∈ K p,
              (1 - (χ (p ^ (2 * k + 1))).re) * gammaResolventMangoldtWeight (p ^ (2 * k + 1))) +
            Real.log p *
              ((∑' k : ℕ,
                  Analysis.exponentialRampLocalCorrection (-1) ((p : ℝ) ^ (k + 1) / x) (k + 1)) /
                Real.sqrt x))) ≤
      M * Real.log (4 * (n : ℝ)) := by
  have hpoint :=
    Finset.sum_le_sum
      (fun p hp ↦
        (gamma_minus_one_actual_prime_cost_le χ (Nat.prime_of_mem_primeFactors (hS hp)) (hχ p hp)
              (K p) hx).trans
          (mul_le_mul_of_nonneg_left (hcost p hp)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hp)).one_le))))
  rw [← Finset.sum_mul] at hpoint
  have hgap := Analysis.gamma_square_only_prime_log_gap_budget hn hd hm hf hdf hfd S hS homit
  have hweighted := mul_le_mul_of_nonneg_left hgap hM
  nlinarith only [hpoint, hweighted]

/-- Character value minus one implies that each selected prime is absent from the
modulus. Apply the arithmetic conductor-gap absorption without an additional
omitted-prime hypothesis. The quantitative combined-cost bound is still required. -/
theorem gamma_neg_one_cost_le_conductor_gap {n d m f : ℕ} (hn : n = d * m ^ 2) (hd : 0 < d)
    (hm : 0 < m) (hf : 0 < f) (hdf : d ∣ f) (hfd : f ≤ 4 * d) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (χ : DirichletCharacter ℂ f) (hχ : ∀ p ∈ S, χ p = -1)
    (K : ℕ → Finset ℕ) {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M)
    (hcost : ∀ p ∈ S, gammaSquareCombinedCost p x ≤ 2 * M) :
    M * Real.log f +
        (∑ p ∈ S,
          ((∑ k ∈ K p,
              (1 - (χ (p ^ (2 * k + 1))).re) * gammaResolventMangoldtWeight (p ^ (2 * k + 1))) +
            Real.log p *
              ((∑' k : ℕ,
                  Analysis.exponentialRampLocalCorrection (-1) ((p : ℝ) ^ (k + 1) / x) (k + 1)) /
                Real.sqrt x))) ≤
      M * Real.log (4 * (n : ℝ)) := by
  exact
    gamma_square_cost_le_conductor_gap hn hd hm hf hdf hfd S hS
      (fun p hp ↦
        Analysis.gamma_minus_one_prime_not_dvd_modulus χ (Nat.prime_of_mem_primeFactors (hS hp))
          (hχ p hp))
      χ hχ K hx hM hcost

/-- The square-prime combined allowance is bounded by the exact odd Euler
cost plus a continuous logarithmic ramp allowance at every x at least one.
This prepares the numerical absorption bound while keeping the Euler signs. -/
theorem gamma_square_combined_cost_le_log {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 1 ≤ x) :
    gammaSquareCombinedCost p x ≤
      2 * gammaPrimeOddEulerCost p +
        (Real.log ((99 / 40 : ℝ) * x) / Real.log p + 1) / Real.sqrt x := by
  exact
    add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add (Analysis.gamma_ramp_count_le_log hp hx) le_rfl)
        (Real.sqrt_nonneg x))

end PseudoPrime.AnalyticNumberTheory.Gamma
