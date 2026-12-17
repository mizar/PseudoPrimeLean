/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughBandMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandMinus25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPlus25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandMinus34
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPlus34

/-! # The logarithmically corrected strong Miller–Rabin criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem first_band_mass : FirstBandMass := by
  intro a ha
  obtain ⟨h₁, h₂⟩ := band_minus_25 ha
  obtain ⟨k₁, k₂⟩ := band_plus_25 ha
  exact ⟨h₁, k₁, h₂, k₂⟩

private theorem second_band_mass : SecondBandMass := by
  intro a ha
  obtain ⟨h₁, h₂, h₃⟩ := band_minus_34 ha
  obtain ⟨k₁, k₂, k₃⟩ := band_plus_34 ha
  exact ⟨h₁, k₁, h₂, k₂, h₃, k₃⟩

/-- Under Dirichlet GRH an odd natural number n greater than one is prime
exactly when it passes every prime base through
max 2 (L² max 0.16 (0.2713 − (2.888 / L) log (1 + L / 5.569))), with L = log n.
The two signed mass certificates close the last exceptional intervals
in the all-range criterion. -/
theorem fixedShort_criterion {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_band_mass hn ho hg first_band_mass second_band_mass

/-- Under Dirichlet GRH every odd composite n greater than one has a
rejecting prime base at most the corrected cutoff at log n. If there
were none, the forward implication of the criterion would give primality. -/
theorem fixedShort_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  by_contra h
  apply hc
  apply (fixedShort_criterion hn ho hg).mp
  exact fun p hp hb ↦ Classical.byContradiction fun hr ↦ h ⟨p, hp, hb, hr⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
