/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch

/-! # Rounding a uniform triple cutoff before applying a coefficient -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A prime witness below the integer cutoff `X` can be rounded down to `B`
using the certified prime gap. The budget then proves the coefficient on
the closed interval without comparing the unrounded cutoff to the coefficient. -/
public theorem BoundOn.uniform_of_cutoff {c a b : ℚ} {X B : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hB : (B : ℝ) ≤ (c : ℝ) * (a : ℝ) ^ 2) (hgap : ∀ q ∈ Finset.Ioc B X, ¬q.Prime)
    (hraw :
      ∀ {n : ℕ},
        1 < n →
          Odd n →
          UniformKorseltTriple n →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log n ≤ (b : ℝ) → HasRejectingPrime n X) :
    BoundOn UniformKorseltTriple c a b := by
  apply BoundOn.of_fixed ha hc hB
  intro n hn ho _ hu hg hlog
  obtain ⟨q, hq, hqX, hrej⟩ := hraw hn ho hu hg hlog
  have hqB : q ≤ B :=
    le_of_not_gt fun hlt ↦ hgap q (Finset.mem_Ioc.mpr ⟨hlt, Nat.cast_le.mp hqX⟩) hq
  exact ⟨q, hq, Nat.cast_le.mpr hqB, hrej⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
