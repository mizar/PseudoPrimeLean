/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointTunedBase

/-! # Fourteen tuned fixed-prime guards and their exact interval selection -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The fourteen tuned fixed-prime profiles in increasing cap order. -/
def allTunedProfiles : Finset LLS.TunedPrimeProfile :=
  {.finite .p23, .finite .p29, .finite .p31, .finite .p37,
    .finite .p41, .finite .p43, .finite .p47, .finite .p53, .finite .p59, .finite .p61,
    .finite .p67, .finite .p71, .finite .p73, .p79}

/-- Every tuned fixed-prime profile belongs to the finite guard set. -/
theorem mem_allTunedProfiles (f : LLS.TunedPrimeProfile) : f ∈ allTunedProfiles := by
  cases f with
  | finite f => cases f <;> decide +kernel
  | p79 => decide +kernel

/-- Valid tuned fixed cutoffs together with the current sharp value form a finite candidate set. -/
noncomputable def tunedFiniteCandidates (n : ℕ) : Finset ℝ := by
  classical
    exact
    insert (sharpWitnessEnvelope n)
      (allTunedProfiles.image fun f ↦
        if Real.log n ≤ (f.logCap : ℝ) then (f.bound : ℝ) else sharpWitnessEnvelope n)

/-- The current sharp value always belongs to the tuned candidate set. -/
theorem tunedFinite_mem_base (n : ℕ) : sharpWitnessEnvelope n ∈ tunedFiniteCandidates n := by
  classical exact Finset.mem_insert_self _ _

/-- The tuned fourteen-profile minimum preserves the specified small-input branch. -/
noncomputable def tunedFiniteWitness (n : ℕ) : ℝ :=
  if n < 3000 then smallIntervalBound n
  else (tunedFiniteCandidates n).min' ⟨_, tunedFinite_mem_base n⟩

/-- The exact ascending-cap selection with current sharp fallback. -/
noncomputable def tunedFiniteSelected (n : ℕ) : ℝ :=
  if n < 3000 then smallIntervalBound n
  else
    if Real.log n ≤ 80901 / 10000 then 23
    else
      if Real.log n ≤ 83320 / 10000 then 29
      else
        if Real.log n ≤ 90031 / 10000 then 31
        else
          if Real.log n ≤ 93961 / 10000 then 37
          else
            if Real.log n ≤ 95875 / 10000 then 41
            else
              if Real.log n ≤ 99619 / 10000 then 43
              else
                if Real.log n ≤ 104895 / 10000 then 47
                else
                  if Real.log n ≤ 109671 / 10000 then 53
                  else
                    if Real.log n ≤ 111199 / 10000 then 59
                    else
                      if Real.log n ≤ 115654 / 10000 then 61
                      else
                        if Real.log n ≤ 118463 / 10000 then 67
                        else
                          if Real.log n ≤ 119879 / 10000 then 71
                          else
                            if Real.log n ≤ 123975 / 10000 then 73
                            else if Real.log n ≤ 126409 / 10000 then 79 else sharpSelectedEnvelope n

/-- Every input below 3000 keeps its small-interval value. -/
theorem tunedFiniteWitness_eq_small {n : ℕ} (hN : n < 3000) :
    tunedFiniteWitness n = smallIntervalBound n := by exact ite_eq_left hN

/-- The tuned guarded minimum never exceeds the current sharp value above one. -/
theorem tunedFiniteWitness_le_sharp {n : ℕ} (_hn : 1 < n) :
    tunedFiniteWitness n ≤ sharpWitnessEnvelope n := by
  classical
  by_cases hN : n < 3000
  · rw [tunedFiniteWitness_eq_small hN, sharpWitness_eq_small hN]
  · rw [tunedFiniteWitness, ite_eq_right hN]
    exact Finset.min'_le _ _ (tunedFinite_mem_base n)

/-- A common lower bound of current sharp and all valid fixed profiles bounds their minimum. -/
theorem tunedFinite_lower_of_candidates {n : ℕ} (_hn : 1 < n) {C : ℝ}
    (hB : C ≤ sharpWitnessEnvelope n)
    (hF : ∀ f : LLS.TunedPrimeProfile, Real.log n ≤ f.logCap → C ≤ f.bound) :
    C ≤ tunedFiniteWitness n := by
  classical
  by_cases hN : n < 3000
  · rw [tunedFiniteWitness_eq_small hN]
    simpa only [sharpWitness_eq_small hN] using hB
  · rw [tunedFiniteWitness, ite_eq_right hN]
    apply Finset.le_min'
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hv
    · rw [he]
      exact hB
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv
      split_ifs with h
      · exact hF f h
      · exact hB

/-- Each applicable tuned fixed profile bounds the guarded minimum. -/
theorem tunedFinite_le_profile (f : LLS.TunedPrimeProfile) {n : ℕ} (hL : Real.log n ≤ f.logCap) :
    tunedFiniteWitness n ≤ f.bound := by
  classical
  by_cases hN : n < 3000
  · rw [tunedFiniteWitness_eq_small hN]
    dsimp only [smallIntervalBound]
    cases f with
    | finite f =>
      cases f <;> split_ifs <;>
        norm_num only [LLS.TunedPrimeProfile.bound, LLS.FinitePrimeProfile.bound, Nat.cast_ofNat]
    | p79 => split_ifs <;> norm_num only [LLS.TunedPrimeProfile.bound, Nat.cast_ofNat]
  · rw [tunedFiniteWitness, ite_eq_right hN]
    have hm :
      (if Real.log n ≤ (f.logCap : ℝ) then (f.bound : ℝ) else sharpWitnessEnvelope n) ∈
        tunedFiniteCandidates n :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, mem_allTunedProfiles f, rfl⟩)
    simpa only [ite_eq_left hL] using Finset.min'_le _ _ hm

/-- The increasing fixed cutoffs respect the ordering of the tuned caps on real levels. -/
theorem tunedFinite_bounds_order (f g : LLS.TunedPrimeProfile) {L : ℝ}
    (hL : (f.previousCap : ℝ) < L) (hG : L ≤ g.logCap) : (f.bound : ℝ) ≤ g.bound := by
  have h : f.previousCap < g.logCap → f.bound ≤ g.bound := by
    cases f with
    | finite f =>
      cases g with
      | finite g => cases f <;> cases g <;> decide +kernel
      | p79 => cases f <;> decide +kernel
    | p79 =>
      cases g with
      | finite g => cases g <;> decide +kernel
      | p79 => decide +kernel
  exact Nat.cast_le.mpr (h (Rat.cast_lt.mp (hL.trans_le hG)))

/-- Each ascending tuned interval selects exactly its fixed prime cutoff. -/
theorem tunedFinite_eq_profile (f : LLS.TunedPrimeProfile) {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hL : (f.previousCap : ℝ) < Real.log n) (hU : Real.log n ≤ f.logCap) :
    tunedFiniteWitness n = f.bound := by
  apply le_antisymm (tunedFinite_le_profile f hU)
  exact
    tunedFinite_lower_of_candidates hn (tunedFinite_base_lower f hn hN hL hU)
      (fun g hG ↦ tunedFinite_bounds_order f g hL hG)

/-- Above the final tuned cap, all fixed guards return the current sharp value. -/
theorem tunedFinite_eq_sharp_of_log {n : ℕ} (hn : 1 < n) (hL : 126409 / 10000 < Real.log n) :
    tunedFiniteWitness n = sharpWitnessEnvelope n := by
  apply le_antisymm (tunedFiniteWitness_le_sharp hn)
  apply tunedFinite_lower_of_candidates hn le_rfl
  intro f hF
  have hmax : f.logCap ≤ LLS.prime79Cap := by
    cases f with
    | finite f => cases f <;> decide +kernel
    | p79 => exact le_rfl
  have hu := hF.trans (Rat.cast_le.mpr hmax)
  norm_num only [LLS.prime79Cap, Rat.cast_div, Rat.cast_ofNat] at hu
  exact (not_lt_of_ge hu hL).elim

/-- For an input at least 3000 above the previous cap, one guard selects the profile
bound up to and including its cap. Above it, continue with the remaining guards.
The three equalities check the explicit selection against the profile data. -/
private theorem tuned_selection_step (f : LLS.TunedPrimeProfile) {n : ℕ} (hn : 1 < n)
    (hN : 3000 ≤ n) {a b c d : ℝ} (hL : a < Real.log n)
    (tail : b < Real.log n → tunedFiniteWitness n = d)
    (cell : (f.previousCap : ℝ) = a ∧ (f.logCap : ℝ) = b ∧ (f.bound : ℝ) = c) :
    tunedFiniteWitness n = if Real.log n ≤ b then c else d := by
  rcases cell with ⟨rfl, rfl, rfl⟩
  split
  next h => exact tunedFinite_eq_profile f hn hN hL h
  next h => exact tail (lt_of_not_ge h)

/-- The guarded minimum equals its fourteen explicit fixed-prime intervals above one. -/
theorem tunedFinite_eq_selected {n : ℕ} (hn : 1 < n) :
    tunedFiniteWitness n = tunedFiniteSelected n := by
  by_cases hN : n < 3000
  · rw [tunedFiniteWitness_eq_small hN]
    exact (ite_eq_left hN).symm
  have hlarge : 3000 ≤ n := le_of_not_gt hN
  have h0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [tunedFiniteSelected, ite_eq_right hN]
  refine tuned_selection_step (.finite .p23) hn hlarge h0 (fun h23 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p29) hn hlarge h23 (fun h29 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p31) hn hlarge h29 (fun h31 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p37) hn hlarge h31 (fun h37 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p41) hn hlarge h37 (fun h41 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p43) hn hlarge h41 (fun h43 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p47) hn hlarge h43 (fun h47 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p53) hn hlarge h47 (fun h53 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p59) hn hlarge h53 (fun h59 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p61) hn hlarge h59 (fun h61 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p67) hn hlarge h61 (fun h67 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p71) hn hlarge h67 (fun h71 ↦ ?_) ?_
  focus refine tuned_selection_step (.finite .p73) hn hlarge h71 (fun h73 ↦ ?_) ?_
  focus refine tuned_selection_step .p79 hn hlarge h73 (fun h79 ↦ ?_) ?_
  · rw [tunedFinite_eq_sharp_of_log hn h79, sharp_eq_selected hn]
  all_goals
    norm_num only [LLS.TunedPrimeProfile.previousCap, LLS.TunedPrimeProfile.logCap,
      LLS.TunedPrimeProfile.bound, LLS.FinitePrimeProfile.tunedCap, LLS.FinitePrimeProfile.bound,
      LLS.prime79Cap, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Nat.cast_ofNat, true_and]

/-- A current least rejecting prime lies below every valid tuned profile and their minimum. -/
theorem exists_least_tunedFiniteWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        (p : ℝ) ≤ tunedFiniteWitness n ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  obtain ⟨p, hp, hr, hb, hm⟩ := exists_least_sharpEnvelope hn ho hc hGRH
  have transfer (f : LLS.TunedPrimeProfile) (hL : Real.log n ≤ f.logCap) : (p : ℝ) ≤ f.bound := by
    obtain ⟨q, hq, hqb, hqr⟩ := exists_prime_tunedProfile f hn ho hc hGRH hL
    exact (Nat.cast_le.mpr (hm q hq hqr)).trans hqb
  exact ⟨p, hp, hr, tunedFinite_lower_of_candidates hn hb transfer, hm⟩

/-- Forget leastness to obtain an actual rejecting prime below the tuned finite minimum. -/
theorem exists_prime_tunedFiniteWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ tunedFiniteWitness n ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hr, hb, _⟩ := exists_least_tunedFiniteWitness hn ho hc hGRH
  exact ⟨p, hp, hb, hr⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
