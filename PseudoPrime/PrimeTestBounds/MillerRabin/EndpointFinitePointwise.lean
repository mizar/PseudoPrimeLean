/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.EndpointFiniteEnvelope

/-! # Monotone pointwise normal form of the thirteen finite principal guards -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The thirteen finite-principal upper guards, with the pointwise cutoff as the base. -/
noncomputable def lowFinitePointwise (L : ℝ) : ℝ :=
  min (LLS.PaperStatements.pointwiseCutoff L)
    (allFiniteProfiles.inf' ⟨_, mem_allFiniteProfiles .p23⟩ fun f ↦
      LLS.PaperStatements.upperGuardPointwise f.logCap f.bound L)

/-- The pointwise normal form increases on all real logarithmic levels. -/
theorem lowFinitePointwise_mono : Monotone lowFinitePointwise := by
  intro L K hLK
  have hp := LLS.PaperStatements.pointwiseCutoff_mono hLK
  have hi :
    (allFiniteProfiles.inf' ⟨_, mem_allFiniteProfiles .p23⟩ fun f ↦
        LLS.PaperStatements.upperGuardPointwise f.logCap f.bound L) ≤
      (allFiniteProfiles.inf' ⟨_, mem_allFiniteProfiles .p23⟩ fun f ↦
        LLS.PaperStatements.upperGuardPointwise f.logCap f.bound K) := by
    apply Finset.le_inf'
    intro f hf
    exact
      (Finset.inf'_le _ hf).trans
        (LLS.PaperStatements.upperGuardPointwise_mono f.logCap f.bound hLK)
  exact le_min ((min_le_left _ _).trans hp) ((min_le_right _ _).trans hi)

/-- A common lower bound of the pointwise base and valid fixed guards bounds their minimum. -/
theorem lowFinitePointwise_lower {L C : ℝ} (hP : C ≤ LLS.PaperStatements.pointwiseCutoff L)
    (hF : ∀ f : LLS.FinitePrimeProfile, L ≤ f.logCap → C ≤ f.bound) : C ≤ lowFinitePointwise L := by
  apply le_min hP
  apply Finset.le_inf'
  intro f _
  dsimp only [LLS.PaperStatements.upperGuardPointwise]
  split_ifs with h
  · exact le_min (hF f h) hP
  · exact hP

/-- The pointwise normal form is at least 23 at every real level. -/
theorem lowFinitePointwise_floor23 (L : ℝ) : (23 : ℝ) ≤ lowFinitePointwise L := by
  apply lowFinitePointwise_lower
  · have hs := (LLS.PaperStatements.pointwiseRadius_spec L).1
    dsimp only [LLS.PaperStatements.pointwiseCutoff]
    nlinarith only [hs]
  · intro f _
    cases f <;> norm_num only [LLS.FinitePrimeProfile.bound, Nat.cast_ofNat]

/-- The pointwise normal form is bounded by its base. -/
theorem lowFinitePointwise_le_base (L : ℝ) :
    lowFinitePointwise L ≤ LLS.PaperStatements.pointwiseCutoff L := by exact min_le_left _ _

/-- Each valid finite-principal guard bounds the pointwise normal form. -/
theorem lowFinitePointwise_le_profile (f : LLS.FinitePrimeProfile) {L : ℝ} (hL : L ≤ f.logCap) :
    lowFinitePointwise L ≤ f.bound := by
  have hi :=
    Finset.inf'_le
      (fun f : LLS.FinitePrimeProfile ↦ LLS.PaperStatements.upperGuardPointwise f.logCap f.bound L)
      (mem_allFiniteProfiles f)
  have hf : LLS.PaperStatements.upperGuardPointwise f.logCap f.bound L ≤ f.bound := by
    rw [LLS.PaperStatements.upperGuardPointwise, ite_eq_left hL]
    exact min_le_left _ _
  exact (min_le_right _ _).trans (hi.trans hf)

/-- Above the final upper cap, all thirteen guards return the pointwise base. -/
theorem lowFinitePointwise_eq_pointwise {L : ℝ} (hL : 12373 / 1000 < L) :
    lowFinitePointwise L = LLS.PaperStatements.pointwiseCutoff L := by
  apply le_antisymm (lowFinitePointwise_le_base L)
  apply lowFinitePointwise_lower le_rfl
  intro f hf
  exact (not_lt_of_ge (hf.trans (finite_logCap_le f)) hL).elim

/-- The pointwise base reaches every fixed cutoff after the preceding strengthened cap. -/
theorem lowFinitePointwise_base_lower (f : LLS.FinitePrimeProfile) {L : ℝ}
    (hL : (lowFinitePreviousCap f : ℝ) < L) :
    (f.bound : ℝ) ≤ LLS.PaperStatements.pointwiseCutoff L := by
  have h64 : (64 : ℝ) ≤ LLS.PaperStatements.pointwiseCutoff L := by
    have hs := (LLS.PaperStatements.pointwiseRadius_spec L).1
    dsimp only [LLS.PaperStatements.pointwiseCutoff]
    nlinarith only [hs]
  cases f
  case p67 => exact upper_bound_le_pointwise .p67 hL
  case p71 => exact upper_bound_le_pointwise .p71 hL
  case p73 => exact upper_bound_le_pointwise .p73 hL
  all_goals
    refine le_trans ?_ h64
    norm_num only [LLS.FinitePrimeProfile.bound, Nat.cast_ofNat]

/-- The increasing fixed bounds respect the ordering of the strengthened caps. -/
theorem lowFinitePointwise_bounds_order (f g : LLS.FinitePrimeProfile) {L : ℝ}
    (hL : (lowFinitePreviousCap f : ℝ) < L) (hG : L ≤ g.logCap) : (f.bound : ℝ) ≤ g.bound := by
  exact Nat.cast_le.mpr (finite_bounds_of_cap_lt f g (Rat.cast_lt.mp (hL.trans_le hG)))

/-- Each new fixed-prime interval is also exact for the pointwise normal form. -/
theorem lowFinitePointwise_eq_profile (f : LLS.FinitePrimeProfile) {L : ℝ}
    (hL : (lowFinitePreviousCap f : ℝ) < L) (hU : L ≤ f.logCap) :
    lowFinitePointwise L = f.bound := by
  apply le_antisymm (lowFinitePointwise_le_profile f hU)
  exact
    lowFinitePointwise_lower (lowFinitePointwise_base_lower f hL)
      (fun g hG ↦ lowFinitePointwise_bounds_order f g hL hG)

/-- Up to the last finite cap, the exact selected value equals the pointwise normal form. -/
theorem lowFinitePointwise_eq_selected {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hU : Real.log n ≤ 12373 / 1000) : lowFinitePointwise (Real.log n) = lowFiniteSelected n := by
  exact
    finite_selection_of_profiles hn hN (fun f ↦ lowFinitePointwise_eq_profile f (L := Real.log n))
      (fun h ↦ (not_lt_of_ge hU h).elim)

/-- On the thirteen fixed-prime intervals, the selected value is at most 73. -/
theorem lowFiniteSelected_le73 {n : ℕ} (hn : 1 < n) (hN : 3000 ≤ n)
    (hU : Real.log n ≤ 12373 / 1000) : lowFiniteSelected n ≤ (73 : ℝ) := by
  rw [← lowFinitePointwise_eq_selected hn hN hU]
  have hp :=
    lowFinitePointwise_le_profile .p73 (L := Real.log n)
      (by
        norm_num only [LLS.FinitePrimeProfile.logCap, Rat.cast_div, Rat.cast_ofNat]
        linarith only [hU])
  simpa only [LLS.FinitePrimeProfile.bound, Nat.cast_ofNat] using hp

end PseudoPrime.PrimeTestBounds.MillerRabin
