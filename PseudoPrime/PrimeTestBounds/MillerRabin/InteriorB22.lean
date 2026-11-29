/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth5Endpoints
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth5Witness
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupplyLow

/-! # Large-index certificate for B22 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm enclosure at the left radius. -/
private theorem left_log :
    (30845 / 10000 : ℝ) ≤ Real.log (1366079 / 62500) ∧
      Real.log (1366079 / 62500) ≤ 30846 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 1366079 / 62500) (j := 4) (n := 48) (lo :=
      30845 / 10000) (hi := 30846 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the left radius. -/
private theorem left_root :
    (46751 / 10000 : ℝ) ≤ Real.sqrt (1366079 / 62500) ∧
      Real.sqrt (1366079 / 62500) ≤ 46752 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the left radius is strictly positive. -/
private theorem left_pos :
    0 < interiorWidthGap 5 (81 / 100) (5863 / 12500) 450 594 1902 (1366079 / 62500) := by
  exact
    interior_width5_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) left_log (by norm_num only) left_root (by norm_num only) (by norm_num only)

/-- Rational logarithm enclosure at the right radius. -/
private theorem right_log :
    (32502 / 10000 : ℝ) ≤ Real.log (64493 / 2500) ∧ Real.log (64493 / 2500) ≤ 32503 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 64493 / 2500) (j := 4) (n := 48) (lo :=
      32502 / 10000) (hi := 32503 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the right radius. -/
private theorem right_root :
    (50790 / 10000 : ℝ) ≤ Real.sqrt (64493 / 2500) ∧ Real.sqrt (64493 / 2500) ≤ 50791 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the right radius is strictly positive. -/
private theorem right_pos :
    0 < interiorWidthGap 5 (81 / 100) (5863 / 12500) 450 594 1902 (64493 / 2500) := by
  exact
    interior_width5_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) right_log (by norm_num only) right_root (by norm_num only)
      (by norm_num only)

/-- The radius gap remains positive by the endpoint and curvature checks. -/
private theorem gap_pos {r : ℝ} (hr : r ∈ Set.Icc (1366079 / 62500 : ℝ) (64493 / 2500 : ℝ)) :
    0 < interiorWidthGap 5 (81 / 100) (5863 / 12500) 450 594 1902 r :=
  interior_width_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) left_log.1
    interior_log17_bounds.2 interior_sqrt17_bounds.1 right_root.2 (by norm_num only) left_pos
    right_pos hr

/-- On the stated log band and above Fermat index 450, the width-five
comparison yields a rejecting prime at coefficient `11/50` under GRH. -/
public theorem exists_reject_b22_large {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hi : 450 ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (233 / 5 : ℝ) (55 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (11 / 50 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let r := (5863 / 12500 : ℝ) * Real.log n
  have hr : r ∈ Set.Icc (1366079 / 62500 : ℝ) (64493 / 2500 : ℝ) := by
    have hlo := hL.1
    have hhi := hL.2
    constructor <;> dsimp only [r] <;> linarith only [hlo, hhi]
  have h₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ (1366079 / 62500 : ℝ)).trans hr.1
  have h₂ : (17 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (17 : ℝ) ≤ (1366079 / 62500 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₃ : Real.log r ≤ 4 :=
    ((Real.log_le_log (zero_lt_one.trans_le h₁) hr.2).trans right_log.2).trans (by norm_num only)
  have h₄ : r ^ 2 < (1423 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hr.2 2).trans_lt (by norm_num only)
  exact
    exists_reject_width5_cell hn ho (by norm_num only) hi hg (s := 5863 / 12500) (by norm_num only)
      (by norm_num only) rfl h₁ h₂ h₃ (fun _ ht ↦ psi81_before1423 ht.1 (ht.2.trans_lt h₄))
      (gap_pos hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
