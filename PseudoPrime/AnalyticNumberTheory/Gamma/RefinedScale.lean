/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaRefinedScale
public import PseudoPrime.AnalyticNumberTheory.Gamma.SmallPrimeCosts
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The prescribed logarithmic scale for the refined Gamma bound -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- At the prescribed refined scale and throughout L>=100 log ten, all
minus-one losses from the odd ambient input are absorbed by the conductor
gap. The scale threshold and every odd-prime numerical condition have been
proved, leaving only the arithmetic decomposition and character inputs. -/
theorem gamma_refined_scale_actual_cost_absorbed {n d m f : ℕ} (hn : n = d * m ^ 2) (hodd : Odd n)
    (hd : 0 < d) (hm : 0 < m) (hf : 0 < f) (hdf : d ∣ f) (hfd : f ≤ 4 * d) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (χ : DirichletCharacter ℂ f) (hχ : ∀ p ∈ S, χ p = -1)
    (K : ℕ → Finset ℕ) {L : ℝ} (hL : 100 * Real.log 10 ≤ L) :
    (11783423 / 25000000 : ℝ) * Real.log f +
        (∑ p ∈ S,
          ((∑ k ∈ K p,
              (1 - (χ (p ^ (2 * k + 1))).re) * gammaResolventMangoldtWeight (p ^ (2 * k + 1))) +
            Real.log p *
              ((∑' k : ℕ,
                  Analysis.exponentialRampLocalCorrection (-1)
                    ((p : ℝ) ^ (k + 1) / Analysis.gammaRefinedScale L) (k + 1)) /
                Real.sqrt (Analysis.gammaRefinedScale L)))) ≤
      (11783423 / 25000000 : ℝ) * Real.log (4 * (n : ℝ)) := by
  exact
    gamma_odd_input_cost_le_conductor_gap hn hodd hd hm hf hdf hfd S hS χ hχ K
      (by linarith only [Analysis.gamma_refined_scale_ge_twenty_thousand hL])

/-- For an odd input n>=10^100, use L=log n and the prescribed scale
to absorb every selected minus-one prime loss by the conductor gap.
The actual input bound supplies the logarithmic range, completing the
connection from the local analytic certificate to the intended scale. -/
theorem gamma_refined_input_actual_cost_absorbed {n d m f : ℕ} (hn : n = d * m ^ 2) (hodd : Odd n)
    (hd : 0 < d) (hm : 0 < m) (hf : 0 < f) (hdf : d ∣ f) (hfd : f ≤ 4 * d) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (χ : DirichletCharacter ℂ f) (hχ : ∀ p ∈ S, χ p = -1)
    (K : ℕ → Finset ℕ) (hlarge : 10 ^ 100 ≤ n) :
    (11783423 / 25000000 : ℝ) * Real.log f +
        (∑ p ∈ S,
          ((∑ k ∈ K p,
              (1 - (χ (p ^ (2 * k + 1))).re) * gammaResolventMangoldtWeight (p ^ (2 * k + 1))) +
            Real.log p *
              ((∑' k : ℕ,
                  Analysis.exponentialRampLocalCorrection (-1)
                    ((p : ℝ) ^ (k + 1) / Analysis.gammaRefinedScale (Real.log n)) (k + 1)) /
                Real.sqrt (Analysis.gammaRefinedScale (Real.log n))))) ≤
      (11783423 / 25000000 : ℝ) * Real.log (4 * (n : ℝ)) := by
  exact
    gamma_refined_scale_actual_cost_absorbed hn hodd hd hm hf hdf hfd S hS χ hχ K
      (Analysis.gamma_refined_log_range_of_decimal hlarge)

end PseudoPrime.AnalyticNumberTheory.Gamma
