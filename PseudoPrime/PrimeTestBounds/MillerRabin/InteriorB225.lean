/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth5Endpoints
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthCaps
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657

/-! # Large-index certificate for B225 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm enclosure at the left radius. -/
private theorem left_log :
    (30957 / 10000 : ℝ) ≤ Real.log (5526061 / 250000) ∧
      Real.log (5526061 / 250000) ≤ 30958 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 5526061 / 250000) (j := 5) (n := 48) (lo :=
      30957 / 10000) (hi := 30958 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the left radius. -/
private theorem left_root :
    (47015 / 10000 : ℝ) ≤ Real.sqrt (5526061 / 250000) ∧
      Real.sqrt (5526061 / 250000) ≤ 47016 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the left radius is strictly positive. -/
private theorem left_pos :
    0 < interiorWidthGap (5) (81 / 100) (23717 / 50000) 400 594 1902 (5526061 / 250000) := by
  exact
    interior_width_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) left_log.1
      left_log.2 (by norm_num only) interior_log17_bounds.1 interior_log17_bounds.2
      interior_sqrt17_bounds.2 (by norm_num only) left_root.1 left_root.2 (by norm_num only)
      (by norm_num only)

/-- Rational logarithm enclosure at the right radius. -/
private theorem right_log :
    (37539 / 10000 : ℝ) ≤ Real.log (213453 / 5000) ∧ Real.log (213453 / 5000) ≤ 37540 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 213453 / 5000) (j := 6) (n := 48) (lo :=
      37539 / 10000) (hi := 37540 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the right radius. -/
private theorem right_root :
    (65338 / 10000 : ℝ) ≤ Real.sqrt (213453 / 5000) ∧ Real.sqrt (213453 / 5000) ≤ 65339 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the right radius is strictly positive. -/
private theorem right_pos :
    0 < interiorWidthGap (5) (81 / 100) (23717 / 50000) 400 594 1902 (213453 / 5000) := by
  exact
    interior_width_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) right_log.1
      right_log.2 (by norm_num only) interior_log17_bounds.1 interior_log17_bounds.2
      interior_sqrt17_bounds.2 (by norm_num only) right_root.1 right_root.2 (by norm_num only)
      (by norm_num only)

/-- The radius gap remains positive by the endpoint and curvature checks. -/
private theorem gap_pos {r : ℝ} (hr : r ∈ Set.Icc (5526061 / 250000 : ℝ) (213453 / 5000 : ℝ)) :
    0 < interiorWidthGap (5) (81 / 100) (23717 / 50000) 400 594 1902 r :=
  interior_width_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) left_log.1
    interior_log17_bounds.2 interior_sqrt17_bounds.1 right_root.2 (by norm_num only) left_pos
    right_pos hr

/-- On the stated log band and above Fermat index 400, the variable-width
comparison yields a rejecting prime at coefficient `11/50` under GRH. -/
public theorem exists_reject_b225_large {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hi : 400 ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (233 / 5 : ℝ) (90 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (9 / 40 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let r := (23717 / 50000 : ℝ) * Real.log n
  have hr : r ∈ Set.Icc (5526061 / 250000 : ℝ) (213453 / 5000 : ℝ) := by
    have hlo := hL.1
    have hhi := hL.2
    constructor <;> dsimp only [r] <;> linarith only [hlo, hhi]
  have h₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ (5526061 / 250000 : ℝ)).trans hr.1
  have h₂ : (17 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (17 : ℝ) ≤ (5526061 / 250000 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₃ := (Real.log_le_log (zero_lt_one.trans_le h₁) hr.2).trans right_log.2
  have h₄ : r ^ 2 < (2657 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hr.2 2).trans_lt (by norm_num only)
  exact
    exists_reject_width_cell hn ho (by norm_num only) hi hg (by norm_num only) (by norm_num only)
      interior_width5_caps.1 interior_width5_caps.2 (s := 23717 / 50000) (by norm_num only)
      (by norm_num only) rfl h₁ h₂ (by linarith only [h₃]) (by linarith only [h₃])
      (fun _ ht ↦ psi81_before2657 ht.1 (ht.2.trans_lt h₄)) (gap_pos hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
