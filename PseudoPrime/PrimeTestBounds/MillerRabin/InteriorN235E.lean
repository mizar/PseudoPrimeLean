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
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply21539

/-! # Large-index certificate for N235E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm enclosure at the left radius. -/
private theorem left_log :
    (49106 / 10000 : ℝ) ≤ Real.log (84833 / 625) ∧ Real.log (84833 / 625) ≤ 49107 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 84833 / 625) (j := 7) (n := 16) (lo :=
      49106 / 10000) (hi := 49107 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the left radius. -/
private theorem left_root :
    (116504 / 10000 : ℝ) ≤ Real.sqrt (84833 / 625) ∧ Real.sqrt (84833 / 625) ≤ 116505 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the left radius is strictly positive. -/
private theorem left_pos :
    0 < interiorWidthGap (11 / 2) (81 / 100) (12119 / 25000) 310 979 2442 (84833 / 625) := by
  exact
    interior_width_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) left_log.1
      left_log.2 (by norm_num only) interior_log17_bounds.1 interior_log17_bounds.2
      interior_sqrt17_bounds.2 (by norm_num only) left_root.1 left_root.2 (by norm_num only)
      (by norm_num only)

/-- Rational logarithm enclosure at the right radius. -/
private theorem right_log :
    (49213 / 10000 : ℝ) ≤ Real.log (3429677 / 25000) ∧
      Real.log (3429677 / 25000) ≤ 49214 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 3429677 / 25000) (j := 7) (n := 16) (lo :=
      49213 / 10000) (hi := 49214 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the right radius. -/
private theorem right_root :
    (117126 / 10000 : ℝ) ≤ Real.sqrt (3429677 / 25000) ∧
      Real.sqrt (3429677 / 25000) ≤ 117127 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the right radius is strictly positive. -/
private theorem right_pos :
    0 < interiorWidthGap (11 / 2) (81 / 100) (12119 / 25000) 310 979 2442 (3429677 / 25000) := by
  exact
    interior_width_endpoint_pos (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) right_log.1
      right_log.2 (by norm_num only) interior_log17_bounds.1 interior_log17_bounds.2
      interior_sqrt17_bounds.2 (by norm_num only) right_root.1 right_root.2 (by norm_num only)
      (by norm_num only)

/-- The radius gap remains positive by the endpoint and curvature checks. -/
private theorem gap_pos {r : ℝ} (hr : r ∈ Set.Icc (84833 / 625 : ℝ) (3429677 / 25000 : ℝ)) :
    0 < interiorWidthGap (11 / 2) (81 / 100) (12119 / 25000) 310 979 2442 r :=
  interior_width_gap_pos (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) left_log.1
    interior_log17_bounds.2 interior_sqrt17_bounds.1 right_root.2 (by norm_num only) left_pos
    right_pos hr

/-- On the stated log band and above Fermat index 310, the variable-width
comparison yields a rejecting prime at coefficient `47/200` under GRH. -/
public theorem exists_reject_n235e_large {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hi : 310 ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (280 : ℝ) (283 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (47 / 200 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let r := (12119 / 25000 : ℝ) * Real.log n
  have hr : r ∈ Set.Icc (84833 / 625 : ℝ) (3429677 / 25000 : ℝ) := by
    have hlo := hL.1
    have hhi := hL.2
    constructor <;> dsimp only [r] <;> linarith only [hlo, hhi]
  have h₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ (84833 / 625 : ℝ)).trans hr.1
  have h₂ : (17 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (17 : ℝ) ≤ (84833 / 625 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₃ := (Real.log_le_log (zero_lt_one.trans_le h₁) hr.2).trans right_log.2
  have h₄ : r ^ 2 < (21539 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hr.2 2).trans_lt (by norm_num only)
  exact
    exists_reject_width_cell hn ho (by norm_num only) hi hg (by norm_num only) (by norm_num only)
      interior_width55_caps.1 interior_width55_caps.2 (s := 12119 / 25000) (by norm_num only)
      (by norm_num only) rfl h₁ h₂ (by linarith only [h₃]) (by linarith only [h₃])
      (fun _ ht ↦ psi81_before21539 ht.1 (ht.2.trans_lt h₄)) (gap_pos hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
