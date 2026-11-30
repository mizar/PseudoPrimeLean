/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorLowEnclosures
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth5Endpoints
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthCaps
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657

/-! # Large-index certificate for N22E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm enclosure at the left radius. -/
private theorem left_log :
    (37427 / 10000 : ℝ) ≤ Real.log (52767 / 1250) ∧ Real.log (52767 / 1250) ≤ 37428 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 52767 / 1250) (j := 5) (n := 16) (lo :=
      37427 / 10000) (hi := 37428 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the left radius. -/
private theorem left_root :
    (64971 / 10000 : ℝ) ≤ Real.sqrt (52767 / 1250) ∧ Real.sqrt (52767 / 1250) ≤ 64972 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the left radius is strictly positive. -/
private theorem left_pos :
    0 <
      interiorWidthGap (5) (81 / 100) (5863 / 12500) 210 594 1902 (52767 / 1250) +
        ((18738491 / 10000000) * (30 - 2 * Real.log (52767 / 1250)) - 191285 / 1000000) := by
  have h :=
    interior_width_endpoint_gt (a := 5) (η := 81 / 100) (s := 5863 / 12500) (J := 210) (A := 594)
      (B := 1902) (threshold :=
      -((18738491 / 10000000) * (30 - 2 * (37428 / 10000)) - 191285 / 1000000)) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) left_log.1 left_log.2 (by norm_num only) interior_log17_bounds.1
      interior_log17_bounds.2 interior_sqrt17_bounds.2 (by norm_num only) left_root.1 left_root.2
      (by norm_num only) (by norm_num only)
  linarith only [h, left_log.2]

/-- Rational logarithm enclosure at the right radius. -/
private theorem right_log :
    (38380 / 10000 : ℝ) ≤ Real.log (580437 / 12500) ∧
      Real.log (580437 / 12500) ≤ 38381 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 580437 / 12500) (j := 6) (n := 16) (lo :=
      38380 / 10000) (hi := 38381 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the right radius. -/
private theorem right_root :
    (68143 / 10000 : ℝ) ≤ Real.sqrt (580437 / 12500) ∧ Real.sqrt (580437 / 12500) ≤ 68144 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the right radius is strictly positive. -/
private theorem right_pos :
    0 <
      interiorWidthGap (5) (81 / 100) (5863 / 12500) 210 594 1902 (580437 / 12500) +
        ((18738491 / 10000000) * (30 - 2 * Real.log (580437 / 12500)) - 191285 / 1000000) := by
  have h :=
    interior_width_endpoint_gt (a := 5) (η := 81 / 100) (s := 5863 / 12500) (J := 210) (A := 594)
      (B := 1902) (threshold :=
      -((18738491 / 10000000) * (30 - 2 * (38381 / 10000)) - 191285 / 1000000)) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) right_log.1 right_log.2 (by norm_num only) interior_log17_bounds.1
      interior_log17_bounds.2 interior_sqrt17_bounds.2 (by norm_num only) right_root.1 right_root.2
      (by norm_num only) (by norm_num only)
  linarith only [h, right_log.2]

/-- The radius gap remains positive by the endpoint and curvature checks. -/
private theorem gap_pos {r : ℝ} (hr : r ∈ Set.Icc (52767 / 1250 : ℝ) (580437 / 12500 : ℝ)) :
    0 <
      interiorWidthGap (5) (81 / 100) (5863 / 12500) 210 594 1902 r +
        ((18738491 / 10000000) * (30 - 2 * Real.log r) - 191285 / 1000000) := by
  have h :=
    interior_width_credit_pos (a := 5) (η := 81 / 100) (s := 5863 / 12500) (J := 210) (A := 594)
      (B := 1902) (α := 18738491 / 10000000) (β := -191285 / 1000000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) left_log.1 interior_log17_bounds.2
      interior_sqrt17_bounds.1 right_root.2 (by norm_num only)
      (by
        simpa only [show (6 * (5) : ℝ) = 30 by norm_num only, neg_div, sub_eq_add_neg] using
          left_pos)
      (by
        simpa only [show (6 * (5) : ℝ) = 30 by norm_num only, neg_div, sub_eq_add_neg] using
          right_pos)
      hr
  simpa only [show (6 * (5) : ℝ) = 30 by norm_num only, neg_div, sub_eq_add_neg] using h

/-- On the stated log band and above Fermat index 210, the variable-width
comparison yields a rejecting prime at coefficient `11/50` under GRH. -/
public theorem exists_reject_n22e_large {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hi : 210 ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (90 : ℝ) (99 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (11 / 50 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let r := (5863 / 12500 : ℝ) * Real.log n
  have hr : r ∈ Set.Icc (52767 / 1250 : ℝ) (580437 / 12500 : ℝ) := by
    have hlo := hL.1
    have hhi := hL.2
    constructor <;> dsimp only [r] <;> linarith only [hlo, hhi]
  have h₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ (52767 / 1250 : ℝ)).trans hr.1
  have h₂ : (17 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (17 : ℝ) ≤ (52767 / 1250 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₃ : Real.log r ≤ 4 :=
    ((Real.log_le_log (zero_lt_one.trans_le h₁) hr.2).trans right_log.2).trans (by norm_num only)
  have h₄ : r ^ 2 < (2657 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hr.2 2).trans_lt (by norm_num only)
  exact
    exists_reject_width_credit_cell hn ho (by norm_num only) hi hg (a := 5) (η := 81 / 100) (A :=
      594) (B := 1902) (by norm_num only) (by norm_num only) interior_width5_caps.1
      interior_width5_caps.2 (s := 5863 / 12500) (by norm_num only) (by norm_num only) rfl h₁ h₂
      (by linarith only [h₃]) (by linarith only [h₃])
      (fun _ ht ↦ psi81_before2657 ht.1 (ht.2.trans_lt h₄))
      (by
        simpa only [show (6 * (5) : ℝ) = 30 by norm_num only] using
          interior_low_integral_lower (a := 5) (by linarith only [h₃]))
      (gap_pos hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
