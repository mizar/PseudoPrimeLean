/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointFinitePrincipal
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedIntervalSelection
public import PseudoPrime.LLS.PaperStatements.EndpointFiniteRoundCells

/-! # Strict finite-principal improvement over the current refined envelope -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Embed the nine existing low profiles into the thirteen finite-principal profiles. -/
def lowPrincipalProfile : LLS.PaperStatements.LowPrimeProfile → LLS.FinitePrimeProfile
  | .p23 => .p23
  | .p29 => .p29
  | .p31 => .p31
  | .p37 => .p37
  | .p41 => .p41
  | .p43 => .p43
  | .p47 => .p47
  | .p53 => .p53
  | .p59 => .p59

/-- Each tightened interval below 59 extends into the next low-prime interval.
Compare the old upper endpoint with the successor's lower endpoint and check that
the new upper endpoint stays inside it. The final interval uses the fixed 61 bound. -/
private theorem principal_successor (f : LLS.PaperStatements.LowPrimeProfile) :
    f = .p59 ∨
      ∃ g : LLS.PaperStatements.LowPrimeProfile,
        tightLowPreviousCap g = (f.tightLogCap : ℝ) ∧
          (lowPrincipalProfile f).logCap ≤ g.tightLogCap ∧ g.bound = f.nextPrime := by
  cases f
  case' p23 => refine Or.inr ⟨.p29, ?_⟩
  case' p29 => refine Or.inr ⟨.p31, ?_⟩
  case' p31 => refine Or.inr ⟨.p37, ?_⟩
  case' p37 => refine Or.inr ⟨.p41, ?_⟩
  case' p41 => refine Or.inr ⟨.p43, ?_⟩
  case' p43 => refine Or.inr ⟨.p47, ?_⟩
  case' p47 => refine Or.inr ⟨.p53, ?_⟩
  case' p53 => refine Or.inr ⟨.p59, ?_⟩
  case p59 => exact Or.inl rfl
  all_goals
    norm_num only [tightLowPreviousCap, lowPrincipalProfile, LLS.FinitePrimeProfile.logCap,
      LLS.PaperStatements.LowPrimeProfile.tightLogCap, LLS.PaperStatements.LowPrimeProfile.bound,
      LLS.PaperStatements.LowPrimeProfile.nextPrime, Rat.cast_div, Rat.cast_ofNat, true_and]

/-- Between each current and strengthened cap, the current selected value is the next prime. -/
theorem finitePrincipal_low_current (f : LLS.PaperStatements.LowPrimeProfile) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) (hL : (f.tightLogCap : ℝ) < Real.log n)
    (hU : Real.log n ≤ (lowPrincipalProfile f).logCap) :
    refinedSelectedEnvelope n = f.nextPrime := by
  rcases principal_successor f with rfl | ⟨g, hprev, hcap, hbound⟩
  · norm_num only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, lowPrincipalProfile,
      LLS.FinitePrimeProfile.logCap, Rat.cast_div, Rat.cast_ofNat] at hL hU
    rw [refinedSelected_eq_next_low hn (by linarith only [hL]) (by linarith only [hU]), ←
      next_eq_selected hn, next_eq_fixed61 hn hN (by linarith only [hL]) (by linarith only [hU])]
    norm_num only [LLS.PaperStatements.LowPrimeProfile.nextPrime, Nat.cast_ofNat]
  rw [← hprev] at hL
  rw [refinedSelected_eq_profile g hn hN hL (hU.trans (Rat.cast_le.mpr hcap)), hbound]

/-- All nine strengthened low caps strictly beat both current public values on their extensions. -/
theorem finitePrincipal_low_strict (f : LLS.PaperStatements.LowPrimeProfile) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) (hL : (f.tightLogCap : ℝ) < Real.log n)
    (hU : Real.log n ≤ (lowPrincipalProfile f).logCap) :
    ((lowPrincipalProfile f).bound : ℝ) < refinedSelectedEnvelope n ∧
      ((lowPrincipalProfile f).bound : ℝ) < refinedPrimeEnvelope n := by
  have he := finitePrincipal_low_current f hn hN hL hU
  have hp : Nat.Prime f.nextPrime := by cases f <;> decide +kernel
  have hlt : ((lowPrincipalProfile f).bound : ℝ) < f.nextPrime := by
    cases f <;>
      norm_num only [lowPrincipalProfile, LLS.FinitePrimeProfile.bound,
        LLS.PaperStatements.LowPrimeProfile.nextPrime, Nat.cast_ofNat]
  constructor
  · rw [he]
    exact hlt
  · rw [refinedPrimeEnvelope, refined_eq_selected hn, he, primeRound_prime hp]
    exact hlt

/-- In the four upper cells, the selected value is the next envelope.
Use the lower log threshold and the fact that every finite cap is below 63. -/
private theorem finite_to_next {n : ℕ} (hn : 1 < n) (f : LLS.FinitePrimeProfile)
    (hL : 11062 / 1000 < Real.log n) (hU : Real.log n ≤ f.logCap) :
    refinedSelectedEnvelope n = nextWitnessEnvelope n := by
  have hsmall : (f.logCap : ℝ) < 63 := by
    cases f <;> norm_num only [LLS.FinitePrimeProfile.logCap, Rat.cast_div, Rat.cast_ofNat]
  rw [refinedSelected_eq_next_low hn hL (hU.trans_lt hsmall), next_eq_selected hn]

/-- On a closed rounding cell the next envelope reaches the following prime.
Apply the pointwise lower bound to the active minimum, or directly on the last cell. -/
private theorem round_next_lower (c : LLS.PaperStatements.FiniteRoundCell) {n : ℕ} (hn : 1 < n)
    (hL : (c.left : ℝ) ≤ Real.log n) (hU : Real.log n ≤ c.profile.logCap) :
    (c.profile.nextPrime : ℝ) ≤ nextWitnessEnvelope n := by
  have hp := (LLS.PaperStatements.finiteRound_pointwise_lower c hL).le
  cases c <;>
    norm_num only [LLS.PaperStatements.FiniteRoundCell.left,
      LLS.PaperStatements.FiniteRoundCell.profile, LLS.FinitePrimeProfile.logCap,
      LLS.FinitePrimeProfile.nextPrime, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hL hU hp ⊢
  · rw [next_eq_min67 hn (by linarith only [hL]) (by linarith only [hU])]
    exact le_min le_rfl hp
  · rw [next_eq_min71 hn (by linarith only [hL]) (by linarith only [hU])]
    exact le_min le_rfl hp
  · rw [next_eq_min73 hn (by linarith only [hL]) (by linarith only [hU])]
    exact le_min le_rfl hp
  · rw [next_eq_pointwise hn (by linarith only [hL]) (by linarith only [hU])]
    exact hp

/-- On each of the four specified closed cells, both current public cutoffs reach the next prime. -/
theorem finitePrincipal_upper_current (c : LLS.PaperStatements.FiniteRoundCell) {n : ℕ} (hn : 1 < n)
    (hL : (c.left : ℝ) ≤ Real.log n) (hU : Real.log n ≤ c.profile.logCap) :
    (c.profile.nextPrime : ℝ) ≤ refinedSelectedEnvelope n ∧
      (c.profile.nextPrime : ℝ) ≤ refinedPrimeEnvelope n := by
  have hlarge : 11062 / 1000 < Real.log n := by
    cases c <;>
      norm_num only [LLS.PaperStatements.FiniteRoundCell.left, Rat.cast_div,
        Rat.cast_ofNat] at hL <;>
      linarith only [hL]
  have he := finite_to_next hn c.profile hlarge hU
  have hb := round_next_lower c hn hL hU
  have hq : Nat.Prime c.profile.nextPrime := by cases c <;> decide +kernel
  constructor
  · rw [he]
    exact hb
  · rw [refinedPrimeEnvelope, refined_eq_selected hn, he]
    exact prime_le_primeRound hq hb

/-- The last four finite profiles strictly improve both current cutoffs on their closed cells. -/
theorem finitePrincipal_upper_strict (c : LLS.PaperStatements.FiniteRoundCell) {n : ℕ} (hn : 1 < n)
    (hL : (c.left : ℝ) ≤ Real.log n) (hU : Real.log n ≤ c.profile.logCap) :
    (c.profile.bound : ℝ) < refinedSelectedEnvelope n ∧
      (c.profile.bound : ℝ) < refinedPrimeEnvelope n := by
  have hq : (c.profile.bound : ℝ) < c.profile.nextPrime := by
    cases c <;>
      norm_num only [LLS.PaperStatements.FiniteRoundCell.profile, LLS.FinitePrimeProfile.bound,
        LLS.FinitePrimeProfile.nextPrime, Nat.cast_ofNat]
  have hc := finitePrincipal_upper_current c hn hL hU
  exact ⟨hq.trans_le hc.1, hq.trans_le hc.2⟩

/-- The preceding new cap, with zero at the first finite profile. -/
def lowFinitePreviousCap : LLS.FinitePrimeProfile → ℚ
  | .p23 => 0
  | .p29 => 8087 / 1000
  | .p31 => 8325 / 1000
  | .p37 => 8987 / 1000
  | .p41 => 9390 / 1000
  | .p43 => 9583 / 1000
  | .p47 => 9952 / 1000
  | .p53 => 10471 / 1000
  | .p59 => 10955 / 1000
  | .p61 => 11109 / 1000
  | .p67 => 11546 / 1000
  | .p71 => 11830 / 1000
  | .p73 => 11970 / 1000

/-- On a low principal interval the refined bound agrees up to the old cap.
Beyond that cap the strict comparison gives the lower bound for the finite minimum. -/
private theorem lowPrincipal_base_lower (f : LLS.PaperStatements.LowPrimeProfile) {n : ℕ}
    (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (lowFinitePreviousCap (lowPrincipalProfile f) : ℝ) < Real.log n)
    (hU : Real.log n ≤ (lowPrincipalProfile f).logCap) :
    ((lowPrincipalProfile f).bound : ℝ) ≤ refinedSelectedEnvelope n := by
  by_cases hOld : Real.log n ≤ (f.tightLogCap : ℝ)
  · have hprev : tightLowPreviousCap f ≤ (lowFinitePreviousCap (lowPrincipalProfile f) : ℝ) := by
      cases f <;>
        norm_num only [tightLowPreviousCap, lowFinitePreviousCap, lowPrincipalProfile, Rat.cast_div,
          Rat.cast_ofNat]
    have he : (lowPrincipalProfile f).bound = f.bound := by cases f <;> rfl
    rw [refinedSelected_eq_profile f hn hN (hprev.trans_lt hL) hOld, he]
  · exact (finitePrincipal_low_strict f hn hN (lt_of_not_ge hOld) hU).1.le

/-- Above each previous finite cap the pointwise cutoff reaches the prime of the next
upper cell. The minimum radius covers 61. For the other primes the preceding closed
rounding cell starts before the previous cap. -/
theorem upper_bound_le_pointwise (c : LLS.PaperStatements.FiniteRoundCell) {L : ℝ}
    (hL : (lowFinitePreviousCap c.profile : ℝ) < L) :
    (c.profile.bound : ℝ) ≤ LLS.PaperStatements.pointwiseCutoff L := by
  cases c
  case p61 =>
    have hs := LLS.PaperStatements.pointwiseRadius_spec L
    norm_num only [LLS.PaperStatements.FiniteRoundCell.profile, LLS.FinitePrimeProfile.bound,
      Nat.cast_ofNat, LLS.PaperStatements.pointwiseCutoff]
    nlinarith only [hs.1]
  case' p67 => refine (LLS.PaperStatements.finiteRound_pointwise_lower .p61 (L := L) ?_).le
  case' p71 => refine (LLS.PaperStatements.finiteRound_pointwise_lower .p67 (L := L) ?_).le
  case' p73 => refine (LLS.PaperStatements.finiteRound_pointwise_lower .p71 (L := L) ?_).le
  all_goals
    norm_num only [LLS.PaperStatements.FiniteRoundCell.left,
      LLS.PaperStatements.FiniteRoundCell.profile, lowFinitePreviousCap, Rat.cast_div,
      Rat.cast_ofNat] at hL ⊢
    linarith only [hL]

/-- In each upper finite interval the refined envelope is at least its fixed prime.
Transfer to the next envelope and compare the two pieces at the old cap, using
the pointwise estimate for the nonconstant part of either piece. -/
private theorem upper_base_lower (c : LLS.PaperStatements.FiniteRoundCell) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) (hL : (lowFinitePreviousCap c.profile : ℝ) < Real.log n)
    (hU : Real.log n ≤ c.profile.logCap) : (c.profile.bound : ℝ) ≤ refinedSelectedEnvelope n := by
  have hp := upper_bound_le_pointwise c hL
  have hlarge : 11062 / 1000 < Real.log n := by
    cases c <;>
      norm_num only [LLS.PaperStatements.FiniteRoundCell.profile, lowFinitePreviousCap,
        Rat.cast_div, Rat.cast_ofNat] at hL <;>
      linarith only [hL]
  rw [finite_to_next hn c.profile hlarge hU]
  cases c <;>
    norm_num only [LLS.PaperStatements.FiniteRoundCell.profile, lowFinitePreviousCap,
      LLS.FinitePrimeProfile.logCap, LLS.FinitePrimeProfile.bound, Rat.cast_div, Rat.cast_ofNat,
      Nat.cast_ofNat] at hL hU hp ⊢
  · by_cases hOld : Real.log n ≤ 11509 / 1000
    · rw [next_eq_fixed61 hn hN (by linarith only [hL]) hOld]
    · rw [next_eq_min67 hn (lt_of_not_ge hOld) (by linarith only [hU])]
      exact le_min (by norm_num only) hp
  · by_cases hOld : Real.log n ≤ 1179 / 100
    · rw [next_eq_min67 hn (by linarith only [hL]) hOld]
      exact le_min le_rfl hp
    · rw [next_eq_min71 hn (lt_of_not_ge hOld) (by linarith only [hU])]
      exact le_min (by norm_num only) hp
  · by_cases hOld : Real.log n ≤ 1193 / 100
    · rw [next_eq_min71 hn (by linarith only [hL]) hOld]
      exact le_min le_rfl hp
    · rw [next_eq_min73 hn (lt_of_not_ge hOld) (by linarith only [hU])]
      exact le_min (by norm_num only) hp
  · by_cases hOld : Real.log n ≤ 12337 / 1000
    · rw [next_eq_min73 hn (by linarith only [hL]) hOld]
      exact le_min le_rfl hp
    · rw [next_eq_pointwise hn (lt_of_not_ge hOld) (by linarith only [hU])]
      exact hp

/-- A profile selected after the previous new cap is bounded by the current refined value. -/
theorem lowFinite_base_lower (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (lowFinitePreviousCap f : ℝ) < Real.log n) (hU : Real.log n ≤ f.logCap) :
    (f.bound : ℝ) ≤ refinedWitnessEnvelope n := by
  rw [refined_eq_selected hn]
  cases f
  · exact lowPrincipal_base_lower .p23 hn hN hL hU
  · exact lowPrincipal_base_lower .p29 hn hN hL hU
  · exact lowPrincipal_base_lower .p31 hn hN hL hU
  · exact lowPrincipal_base_lower .p37 hn hN hL hU
  · exact lowPrincipal_base_lower .p41 hn hN hL hU
  · exact lowPrincipal_base_lower .p43 hn hN hL hU
  · exact lowPrincipal_base_lower .p47 hn hN hL hU
  · exact lowPrincipal_base_lower .p53 hn hN hL hU
  · exact lowPrincipal_base_lower .p59 hn hN hL hU
  · exact upper_base_lower .p61 hn hN hL hU
  · exact upper_base_lower .p67 hn hN hL hU
  · exact upper_base_lower .p71 hn hN hL hU
  · exact upper_base_lower .p73 hn hN hL hU

end PseudoPrime.PrimeTestBounds.MillerRabin
