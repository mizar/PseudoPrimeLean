/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.EndpointTunedProfiles
public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointTunedComparison
public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointPrime79

/-! # Actual tuned profile witnesses and current sharp lower bounds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every one of fourteen tuned profiles supplies an actual rejecting prime through its cap. -/
theorem exists_prime_tunedProfile (f : LLS.TunedPrimeProfile) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ≤ f.logCap) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ f.bound ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  cases f with
  | finite f => exact exists_prime_finiteTuned f hn ho hc hGRH hL
  | p79 =>
    simpa only [LLS.TunedPrimeProfile.bound, Nat.cast_ofNat] using
      exists_prime_endpoint79 hn ho hc hGRH hL

/-- The least rejecting prime satisfies every applicable tuned profile cutoff. -/
theorem exists_least_tunedProfile (f : LLS.TunedPrimeProfile) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ≤ f.logCap) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ f.bound ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  let : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  exact
    exists_least_prime_reject_of_exists_prime_reject (exists_prime_tunedProfile f hn ho hc hGRH hL)

/-- For each finite profile, compare the previous caps to select the old interval
and use strict improvement in its extension. This covers all tuned primes below 79. -/
private theorem tunedFinite_lower_of_finite (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) (hL : ((LLS.TunedPrimeProfile.finite f).previousCap : ℝ) < Real.log n)
    (hU : Real.log n ≤ f.tunedCap) : (f.bound : ℝ) ≤ sharpSelectedEnvelope n := by
  by_cases hOld : Real.log n ≤ (f.logCap : ℝ)
  · have hprev : lowFinitePreviousCap f ≤ (LLS.TunedPrimeProfile.finite f).previousCap := by
      cases f <;> decide +kernel
    have hlimit : (f.tunedCap : ℝ) < 63 := by
      cases f <;> norm_num only [LLS.FinitePrimeProfile.tunedCap, Rat.cast_div, Rat.cast_ofNat]
    have he := lowFinite_eq_profile f hn hN ((Rat.cast_le.mpr hprev).trans_lt hL) hOld
    rw [sharpSelected_eq_low hN (hU.trans_lt hlimit), ← lowFinite_eq_selected hn, he]
  · exact (finiteTuned_strict f hn hN (lt_of_not_ge hOld) hU).1.le

/-- A newly selected fixed profile is below the current sharp value throughout its interval. -/
theorem tunedFinite_base_lower (f : LLS.TunedPrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (f.previousCap : ℝ) < Real.log n) (hU : Real.log n ≤ f.logCap) :
    (f.bound : ℝ) ≤ sharpWitnessEnvelope n := by
  rw [sharp_eq_selected hn]
  cases f with
  | finite f => exact tunedFinite_lower_of_finite f hn hN hL hU
  | p79 =>
    norm_num only [LLS.TunedPrimeProfile.previousCap, LLS.FinitePrimeProfile.tunedCap,
      LLS.TunedPrimeProfile.logCap, LLS.prime79Cap, Rat.cast_div, Rat.cast_ofNat] at hL hU
    rw [sharpSelected_eq_low hN (by linarith only [hU]),
      lowFiniteSelected_eq_refined hn (by linarith only [hL]),
      refined_eq_pointwise_low hn (by linarith only [hL]) (by linarith only [hU])]
    have hp :=
      (LLS.PaperStatements.finiteRound_pointwise_lower .p73 (L := Real.log n)
          (by
            norm_num only [LLS.PaperStatements.FiniteRoundCell.left, Rat.cast_div, Rat.cast_ofNat]
            linarith only [hL])).le
    simpa only [LLS.PaperStatements.FiniteRoundCell.profile, LLS.FinitePrimeProfile.nextPrime,
      LLS.TunedPrimeProfile.bound, Nat.cast_ofNat] using hp

end PseudoPrime.PrimeTestBounds.MillerRabin
