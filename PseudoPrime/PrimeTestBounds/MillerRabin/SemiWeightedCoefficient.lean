/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
public import PseudoPrime.PrimeTestBounds.MillerRabin.SignedWeightedCell

/-! # Transfer signed weights and local anchors to semiprime coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A signed weighted-family certificate and a small larger-factor witness
supply a semiprime coefficient cell. The interval ends at or below the sum
of the local logarithmic cap and the lower bound for the logarithm of twice
the family size. The prime witness cutoff is compared at the left endpoint. -/
theorem BoundOn.semi_weighted {c a b : ℚ} {A D d : ℝ} {B H : ℕ} (S : Finset ℕ) (w : ℕ → ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hB : (B : ℝ) ≤ (c : ℝ) * (a : ℝ) ^ 2) (hend : (b : ℝ) ≤ A + D)
    (hd : 0 < d) (hwpos : ∀ r ∈ S, 1 ≤ w r) (hprime : ∀ r ∈ S, r.Prime) (hcut : ∀ r ∈ S, r ≤ B)
    (hw : ∀ r ∈ S, Real.log r ≤ (w r : ℝ) / d) (hA : Real.log 2 + (H : ℝ) / d ≤ A)
    (hD : D ≤ Real.log ((2 * (weightedPrimeFamily S w H).card : ℕ) : ℝ))
    (hlocal :
      ∀ {n p q : ℕ},
        1 < n →
          Odd n →
          p.Prime →
          q.Prime →
          p < q →
          n = p * q →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log q ≤ A → HasRejectingPrime n B) :
    BoundOn SemiFactors c a b := by
  apply BoundOn.of_fixed ha hc hB
  intro n hn ho _ hsemi hg hL
  obtain ⟨p, q, hp, hq, hpq, hprod⟩ := hsemi
  have hl : max A (Real.log n - D) ≤ A := max_le le_rfl (by linarith only [hL, hend])
  exact
    exists_prime_reject_weighted_cell hn ho hp hq hprod S w H B d hd hwpos hprime hcut hw hA hD
      le_rfl (fun hqA ↦ hlocal hn ho hp hq hpq hprod hg (hqA.trans hl))

end PseudoPrime.PrimeTestBounds.MillerRabin
