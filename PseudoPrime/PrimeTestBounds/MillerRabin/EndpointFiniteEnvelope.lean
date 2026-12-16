/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointFiniteComparison
public import PseudoPrime.LLS.PaperStatements.EndpointPointwiseMonotone

/-! # Thirteen finite principal candidates and their exact interval selection -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The thirteen finite principal profiles in increasing cap order. -/
def allFiniteProfiles : Finset LLS.FinitePrimeProfile :=
  {.p23, .p29, .p31, .p37, .p41, .p43, .p47,
    .p53, .p59, .p61, .p67, .p71, .p73}

/-- Every finite principal profile occurs in the candidate set. -/
theorem mem_allFiniteProfiles (f : LLS.FinitePrimeProfile) : f ∈ allFiniteProfiles := by
  cases f <;> decide +kernel

/-- Valid finite-principal constants and the current refined envelope form a nonempty set. -/
noncomputable def lowFiniteCandidates (n : ℕ) : Finset ℝ := by
  classical
    exact
    insert (refinedWitnessEnvelope n)
      (allFiniteProfiles.image fun f ↦
        if Real.log n ≤ (f.logCap : ℝ) then (f.bound : ℝ) else refinedWitnessEnvelope n)

/-- The current refined value belongs to the finite candidate set. -/
theorem lowFinite_mem_base (n : ℕ) : refinedWitnessEnvelope n ∈ lowFiniteCandidates n := by
  classical exact Finset.mem_insert_self _ _

/-- The guarded thirteen-candidate minimum preserves every input below 3000. -/
noncomputable def lowFiniteWitness (n : ℕ) : ℝ :=
  if n < 3000 then smallIntervalBound n else (lowFiniteCandidates n).min' ⟨_, lowFinite_mem_base n⟩

/-- The exact increasing-cap interval formula with the current refined fallback. -/
noncomputable def lowFiniteSelected (n : ℕ) : ℝ :=
  if n < 3000 then smallIntervalBound n
  else
    if Real.log n ≤ 8087 / 1000 then 23
    else
      if Real.log n ≤ 8325 / 1000 then 29
      else
        if Real.log n ≤ 8987 / 1000 then 31
        else
          if Real.log n ≤ 9390 / 1000 then 37
          else
            if Real.log n ≤ 9583 / 1000 then 41
            else
              if Real.log n ≤ 9952 / 1000 then 43
              else
                if Real.log n ≤ 10471 / 1000 then 47
                else
                  if Real.log n ≤ 10955 / 1000 then 53
                  else
                    if Real.log n ≤ 11109 / 1000 then 59
                    else
                      if Real.log n ≤ 11546 / 1000 then 61
                      else
                        if Real.log n ≤ 11830 / 1000 then 67
                        else
                          if Real.log n ≤ 11970 / 1000 then 71
                          else if Real.log n ≤ 12373 / 1000 then 73 else refinedSelectedEnvelope n

/-- Every natural input below 3000 keeps the small-interval value. -/
theorem lowFiniteWitness_eq_small {n : ℕ} (hN : n < 3000) :
    lowFiniteWitness n = smallIntervalBound n := by exact ite_eq_left hN

/-- The guarded finite-principal minimum is no larger than the current refined value. -/
theorem lowFiniteWitness_le_refined {n : ℕ} (hn : 1 < n) :
    lowFiniteWitness n ≤ refinedWitnessEnvelope n := by
  classical
  by_cases hN : n < 3000
  · rw [lowFiniteWitness_eq_small hN, refined_eq_small hn hN]
  · rw [lowFiniteWitness, ite_eq_right hN]
    exact Finset.min'_le _ _ (lowFinite_mem_base n)

/-- A common lower bound of the current value and valid profiles bounds the new minimum. -/
theorem lowFinite_lower_of_candidates {n : ℕ} (hn : 1 < n) {C : ℝ}
    (hB : C ≤ refinedWitnessEnvelope n)
    (hF : ∀ f : LLS.FinitePrimeProfile, Real.log n ≤ f.logCap → C ≤ f.bound) :
    C ≤ lowFiniteWitness n := by
  classical
  by_cases hN : n < 3000
  · rw [lowFiniteWitness_eq_small hN]
    simpa only [refined_eq_small hn hN] using hB
  · rw [lowFiniteWitness, ite_eq_right hN]
    apply Finset.le_min'
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hv
    · rw [he]
      exact hB
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv
      split_ifs with h
      · exact hF f h
      · exact hB

/-- Every valid fixed profile bounds the guarded finite-principal minimum. -/
theorem lowFinite_le_profile (f : LLS.FinitePrimeProfile) {n : ℕ} (hL : Real.log n ≤ f.logCap) :
    lowFiniteWitness n ≤ f.bound := by
  classical
  by_cases hN : n < 3000
  · rw [lowFiniteWitness_eq_small hN]
    dsimp only [smallIntervalBound]
    cases f <;> split_ifs <;> norm_num only [LLS.FinitePrimeProfile.bound, Nat.cast_ofNat]
  · rw [lowFiniteWitness, ite_eq_right hN]
    have hm :
      (if Real.log n ≤ (f.logCap : ℝ) then (f.bound : ℝ) else refinedWitnessEnvelope n) ∈
        lowFiniteCandidates n :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, mem_allFiniteProfiles f, rfl⟩)
    simpa only [ite_eq_left hL] using Finset.min'_le _ _ hm

/-- The strict ordering of the preceding and current caps forces the corresponding
order on primes. Check all profile pairs over the rationals before casting to the
real levels used by the finite and pointwise minima. -/
theorem finite_bounds_of_cap_lt (f g : LLS.FinitePrimeProfile) :
    lowFinitePreviousCap f < g.logCap → f.bound ≤ g.bound := by
  cases f <;> cases g <;> decide +kernel

/-- Every finite guard ends at or below the cap for 73. Check the rational caps
and cast once to rule out active guards above the last interval in either minimum. -/
theorem finite_logCap_le (f : LLS.FinitePrimeProfile) : (f.logCap : ℝ) ≤ 12373 / 1000 := by
  have hcap : f.logCap ≤ LLS.FinitePrimeProfile.p73.logCap := by cases f <;> decide +kernel
  simpa only [LLS.FinitePrimeProfile.logCap, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_le.mpr hcap : (f.logCap : ℝ) ≤ (LLS.FinitePrimeProfile.p73.logCap : ℝ))

/-- Every profile selected above the preceding cap is no larger than another valid profile. -/
theorem lowFinite_bounds_order (f g : LLS.FinitePrimeProfile) {n : ℕ}
    (hL : (lowFinitePreviousCap f : ℝ) < Real.log n) (hG : Real.log n ≤ g.logCap) :
    (f.bound : ℝ) ≤ g.bound := by
  exact Nat.cast_le.mpr (finite_bounds_of_cap_lt f g (Rat.cast_lt.mp (hL.trans_le hG)))

/-- On each new cap interval, the guarded minimum equals its fixed prime bound. -/
theorem lowFinite_eq_profile (f : LLS.FinitePrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (lowFinitePreviousCap f : ℝ) < Real.log n) (hU : Real.log n ≤ f.logCap) :
    lowFiniteWitness n = f.bound := by
  apply le_antisymm (lowFinite_le_profile f hU)
  exact
    lowFinite_lower_of_candidates hn (lowFinite_base_lower f hn hN hL hU)
      (fun g hG ↦ lowFinite_bounds_order f g hL hG)

/-- Above the final finite cap, the minimum reduces to the current refined envelope. -/
theorem lowFinite_eq_refined_of_log {n : ℕ} (hn : 1 < n) (hL : 12373 / 1000 < Real.log n) :
    lowFiniteWitness n = refinedWitnessEnvelope n := by
  apply le_antisymm (lowFiniteWitness_le_refined hn)
  apply lowFinite_lower_of_candidates hn le_rfl
  intro f hF
  exact (not_lt_of_ge (hF.trans (finite_logCap_le f)) hL).elim

/-- For inputs at least 3000, a value agreeing with each finite profile on its
interval and with the refined selection above the last cap equals the explicit
selection. Check the thirteen guards once for both the numerical and pointwise forms. -/
theorem finite_selection_of_profiles {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n) {w : ℝ}
    (select :
      ∀ f : LLS.FinitePrimeProfile,
        (lowFinitePreviousCap f : ℝ) < Real.log n → Real.log n ≤ f.logCap → w = f.bound)
    (tail : 12373 / 1000 < Real.log n → w = refinedSelectedEnvelope n) :
    w = lowFiniteSelected n := by
  have h0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [lowFiniteSelected, ite_eq_right (not_lt.mpr hN)]
  refine profile_selection_step (select .p23) h0 (fun h23 ↦ ?_) ?_
  focus refine profile_selection_step (select .p29) h23 (fun h29 ↦ ?_) ?_
  focus refine profile_selection_step (select .p31) h29 (fun h31 ↦ ?_) ?_
  focus refine profile_selection_step (select .p37) h31 (fun h37 ↦ ?_) ?_
  focus refine profile_selection_step (select .p41) h37 (fun h41 ↦ ?_) ?_
  focus refine profile_selection_step (select .p43) h41 (fun h43 ↦ ?_) ?_
  focus refine profile_selection_step (select .p47) h43 (fun h47 ↦ ?_) ?_
  focus refine profile_selection_step (select .p53) h47 (fun h53 ↦ ?_) ?_
  focus refine profile_selection_step (select .p59) h53 (fun h59 ↦ ?_) ?_
  focus refine profile_selection_step (select .p61) h59 (fun h61 ↦ ?_) ?_
  focus refine profile_selection_step (select .p67) h61 (fun h67 ↦ ?_) ?_
  focus refine profile_selection_step (select .p71) h67 (fun h71 ↦ ?_) ?_
  focus refine profile_selection_step (select .p73) h71 (fun h73 ↦ ?_) ?_
  · exact tail h73
  all_goals
    norm_num only [lowFinitePreviousCap, LLS.FinitePrimeProfile.logCap,
      LLS.FinitePrimeProfile.bound, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_ofNat,
      true_and]

/-- The numerical minimum equals the explicit thirteen-interval selection
for every input above one. -/
theorem lowFinite_eq_selected {n : ℕ} (hn : 1 < n) : lowFiniteWitness n = lowFiniteSelected n := by
  by_cases hN : n < 3000
  · rw [lowFiniteWitness_eq_small hN]
    exact (ite_eq_left hN).symm
  have hlarge : 3000 ≤ n := le_of_not_gt hN
  refine finite_selection_of_profiles hn hlarge (fun f ↦ lowFinite_eq_profile f hn hlarge) ?_
  intro h73
  rw [lowFinite_eq_refined_of_log hn h73, refined_eq_selected hn]

/-- One current least rejecting prime lies below all thirteen valid finite candidates. -/
theorem exists_least_lowFiniteWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ lowFiniteWitness n ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  obtain ⟨p, hp, hr, hb, hm⟩ := exists_least_refinedEnvelope hn ho hc hGRH
  have transfer (f : LLS.FinitePrimeProfile) (hL : Real.log n ≤ f.logCap) : (p : ℝ) ≤ f.bound := by
    obtain ⟨q, hq, hqb, hqr⟩ := exists_prime_finitePrincipal f hn ho hc hGRH hL
    exact (Nat.cast_le.mpr (hm q hq hqr)).trans hqb
  exact ⟨p, hp, hr, lowFinite_lower_of_candidates hn hb transfer, hm⟩

/-- Forget leastness to obtain an actual prime witness below the new finite minimum. -/
theorem exists_prime_lowFiniteWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) ≤ lowFiniteWitness n ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hr, hb, _⟩ := exists_least_lowFiniteWitness hn ho hc hGRH
  exact ⟨p, hp, hb, hr⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
