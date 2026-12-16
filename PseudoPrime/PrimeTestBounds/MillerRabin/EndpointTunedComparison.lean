/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointFiniteTuned
public import PseudoPrime.PrimeTestBounds.MillerRabin.SharpNormalForm

/-! # Strict tuned finite-principal gains against the current sharp public cutoffs -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Above the old cap for 73 and below 63, the pointwise cutoff is at least 79.
Use the last finite rounding cell for both the extended 73 interval and the new 79 guard. -/
theorem sharp_ge_79_of_log {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n) (hL : 12373 / 1000 < Real.log n)
    (hU : Real.log n < 63) : 79 ≤ sharpSelectedEnvelope n := by
  rw [sharpSelected_eq_low hN hU, lowFiniteSelected_eq_refined hn hL,
    refined_eq_pointwise_low hn hL hU]
  have hp :=
    (LLS.PaperStatements.finiteRound_pointwise_lower .p73 (L := Real.log n)
        (by
          norm_num only [LLS.PaperStatements.FiniteRoundCell.left, Rat.cast_div, Rat.cast_ofNat]
          linarith only [hL])).le
  simpa only [LLS.PaperStatements.FiniteRoundCell.profile, LLS.FinitePrimeProfile.nextPrime,
    Nat.cast_ofNat] using hp

/-- Except at 73, the extension of a finite cap lies in the next original interval.
Check the adjacent rational endpoints and the next prime together for each profile. -/
private theorem finiteTuned_successor (f : LLS.FinitePrimeProfile) :
    f = .p73 ∨
      ∃ g : LLS.FinitePrimeProfile,
        lowFinitePreviousCap g = f.logCap ∧ f.tunedCap ≤ g.logCap ∧ f.nextPrime = g.bound := by
  cases f
  · exact Or.inr ⟨.p29, by decide +kernel⟩
  · exact Or.inr ⟨.p31, by decide +kernel⟩
  · exact Or.inr ⟨.p37, by decide +kernel⟩
  · exact Or.inr ⟨.p41, by decide +kernel⟩
  · exact Or.inr ⟨.p43, by decide +kernel⟩
  · exact Or.inr ⟨.p47, by decide +kernel⟩
  · exact Or.inr ⟨.p53, by decide +kernel⟩
  · exact Or.inr ⟨.p59, by decide +kernel⟩
  · exact Or.inr ⟨.p61, by decide +kernel⟩
  · exact Or.inr ⟨.p67, by decide +kernel⟩
  · exact Or.inr ⟨.p71, by decide +kernel⟩
  · exact Or.inr ⟨.p73, by decide +kernel⟩
  · exact Or.inl rfl

/-- On the extended part of a finite interval the sharp selection reaches the next prime.
Use the adjacent original interval, or the pointwise estimate after the last original cap. -/
private theorem finiteTuned_next_le (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) (hL : (f.logCap : ℝ) < Real.log n) (hU : Real.log n ≤ f.tunedCap) :
    (f.nextPrime : ℝ) ≤ sharpSelectedEnvelope n := by
  have hlim : (f.tunedCap : ℝ) < 63 := by
    cases f <;> norm_num only [LLS.FinitePrimeProfile.tunedCap, Rat.cast_div, Rat.cast_ofNat]
  rcases finiteTuned_successor f with rfl | ⟨g, hprev, hcap, hnext⟩
  · norm_num only [LLS.FinitePrimeProfile.logCap, Rat.cast_div, Rat.cast_ofNat] at hL
    simpa only [LLS.FinitePrimeProfile.nextPrime, Nat.cast_ofNat] using
      sharp_ge_79_of_log hn hN hL (hU.trans_lt hlim)
  rw [← hprev] at hL
  rw [hnext, sharpSelected_eq_low hN (hU.trans_lt hlim), ← lowFinite_eq_selected hn,
    lowFinite_eq_profile g hn hN hL (hU.trans (Rat.cast_le.mpr hcap))]

/-- Across each tuned extension, both current sharp cutoffs reach the next prime. -/
theorem finiteTuned_current_lower (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (f.logCap : ℝ) < Real.log n) (hU : Real.log n ≤ f.tunedCap) :
    (f.nextPrime : ℝ) ≤ sharpSelectedEnvelope n ∧ (f.nextPrime : ℝ) ≤ sharpPrimeEnvelope n := by
  have hb := finiteTuned_next_le f hn hN hL hU
  have hq : Nat.Prime f.nextPrime := by cases f <;> decide +kernel
  refine ⟨hb, ?_⟩
  rw [sharpPrimeEnvelope, sharp_eq_selected hn]
  exact prime_le_primeRound hq hb

/-- Each of the thirteen tuned caps strictly improves both current sharp public cutoffs. -/
theorem finiteTuned_strict (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (f.logCap : ℝ) < Real.log n) (hU : Real.log n ≤ f.tunedCap) :
    (f.bound : ℝ) < sharpSelectedEnvelope n ∧ (f.bound : ℝ) < sharpPrimeEnvelope n := by
  have hq : (f.bound : ℝ) < f.nextPrime := by
    cases f <;>
      norm_num only [LLS.FinitePrimeProfile.bound, LLS.FinitePrimeProfile.nextPrime, Nat.cast_ofNat]
  have hc := finiteTuned_current_lower f hn hN hL hU
  exact ⟨hq.trans_le hc.1, hq.trans_le hc.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
