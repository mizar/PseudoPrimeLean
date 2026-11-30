/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorLowEnclosures
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth475Caps
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidth5Endpoints
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupplyLow

/-! # Large-index certificate for N215E -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm enclosure at the left radius. -/
private theorem left_log :
    (34058 / 10000 : ℝ) ≤ Real.log (18837 / 625) ∧ Real.log (18837 / 625) ≤ 34059 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 18837 / 625) (j := 5) (n := 16) (lo :=
      34058 / 10000) (hi := 34059 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the left radius. -/
private theorem left_root :
    (54899 / 10000 : ℝ) ≤ Real.sqrt (18837 / 625) ∧ Real.sqrt (18837 / 625) ≤ 54900 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the left radius is strictly positive. -/
private theorem left_pos :
    0 <
      interiorWidthGap (19 / 4) (81 / 100) (1449 / 3125) 220 463 1679 (18837 / 625) +
        ((18738491 / 10000000) * ((57 / 2) - 2 * Real.log (18837 / 625)) - 191285 / 1000000) := by
  have h :=
    interior_width_endpoint_gt (a := 19 / 4) (η := 81 / 100) (s := 1449 / 3125) (J := 220) (A :=
      463) (B := 1679) (threshold :=
      -((18738491 / 10000000) * ((57 / 2) - 2 * (34059 / 10000)) - 191285 / 1000000))
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) left_log.1 left_log.2 (by norm_num only)
      interior_log17_bounds.1 interior_log17_bounds.2 interior_sqrt17_bounds.2 (by norm_num only)
      left_root.1 left_root.2 (by norm_num only) (by norm_num only)
  linarith only [h, left_log.2]

/-- Rational logarithm enclosure at the right radius. -/
private theorem right_log :
    (34799 / 10000 : ℝ) ≤ Real.log (20286 / 625) ∧ Real.log (20286 / 625) ≤ 34800 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 20286 / 625) (j := 5) (n := 16) (lo :=
      34799 / 10000) (hi := 34800 / 10000) (by decide +kernel)

/-- Rational square-root enclosure at the right radius. -/
private theorem right_root :
    (56971 / 10000 : ℝ) ≤ Real.sqrt (20286 / 625) ∧ Real.sqrt (20286 / 625) ≤ 56972 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- The gap at the right radius is strictly positive. -/
private theorem right_pos :
    0 <
      interiorWidthGap (19 / 4) (81 / 100) (1449 / 3125) 220 463 1679 (20286 / 625) +
        ((18738491 / 10000000) * ((57 / 2) - 2 * Real.log (20286 / 625)) - 191285 / 1000000) := by
  have h :=
    interior_width_endpoint_gt (a := 19 / 4) (η := 81 / 100) (s := 1449 / 3125) (J := 220) (A :=
      463) (B := 1679) (threshold :=
      -((18738491 / 10000000) * ((57 / 2) - 2 * (34800 / 10000)) - 191285 / 1000000))
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) right_log.1 right_log.2 (by norm_num only)
      interior_log17_bounds.1 interior_log17_bounds.2 interior_sqrt17_bounds.2 (by norm_num only)
      right_root.1 right_root.2 (by norm_num only) (by norm_num only)
  linarith only [h, right_log.2]

/-- The radius gap remains positive by the endpoint and curvature checks. -/
private theorem gap_pos {r : ℝ} (hr : r ∈ Set.Icc (18837 / 625 : ℝ) (20286 / 625 : ℝ)) :
    0 <
      interiorWidthGap (19 / 4) (81 / 100) (1449 / 3125) 220 463 1679 r +
        ((18738491 / 10000000) * ((57 / 2) - 2 * Real.log r) - 191285 / 1000000) := by
  have h :=
    interior_width_credit_pos (a := 19 / 4) (η := 81 / 100) (s := 1449 / 3125) (J := 220) (A := 463)
      (B := 1679) (α := 18738491 / 10000000) (β := -191285 / 1000000) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) left_log.1 interior_log17_bounds.2
      interior_sqrt17_bounds.1 right_root.2 (by norm_num only)
      (by
        simpa only [show (6 * (19 / 4) : ℝ) = (57 / 2) by norm_num only, neg_div,
          sub_eq_add_neg] using left_pos)
      (by
        simpa only [show (6 * (19 / 4) : ℝ) = (57 / 2) by norm_num only, neg_div,
          sub_eq_add_neg] using right_pos)
      hr
  simpa only [show (6 * (19 / 4) : ℝ) = (57 / 2) by norm_num only, neg_div, sub_eq_add_neg] using h

/-- On the stated log band and above Fermat index 220, the variable-width
comparison yields a rejecting prime at coefficient `43/200` under GRH. -/
public theorem exists_reject_n215e_large {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hi : 220 ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (65 : ℝ) (70 : ℝ)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ (43 / 200 : ℝ) * (Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  let r := (1449 / 3125 : ℝ) * Real.log n
  have hr : r ∈ Set.Icc (18837 / 625 : ℝ) (20286 / 625 : ℝ) := by
    have hlo := hL.1
    have hhi := hL.2
    constructor <;> dsimp only [r] <;> linarith only [hlo, hhi]
  have h₁ : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ (18837 / 625 : ℝ)).trans hr.1
  have h₂ : (17 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (17 : ℝ) ≤ (18837 / 625 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h₃ : Real.log r ≤ 7 / 2 :=
    ((Real.log_le_log (zero_lt_one.trans_le h₁) hr.2).trans right_log.2).trans (by norm_num only)
  have h₄ : r ^ 2 < (1423 : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans h₁) hr.2 2).trans_lt (by norm_num only)
  exact
    exists_reject_width_credit_cell hn ho (by norm_num only) hi hg (a := 19 / 4) (η := 81 / 100)
      (A := 463) (B := 1679) (by norm_num only) (by norm_num only) interior_width19_4_caps.1
      interior_width19_4_caps.2 (s := 1449 / 3125) (by norm_num only) (by norm_num only) rfl h₁ h₂
      (by linarith only [h₃]) (by linarith only [h₃])
      (fun _ ht ↦ psi81_before1423 ht.1 (ht.2.trans_lt h₄))
      (by
        simpa only [show (6 * (19 / 4) : ℝ) = (57 / 2) by norm_num only] using
          interior_low_integral_lower (a := 19 / 4) (by linarith only [h₃]))
      (gap_pos hr)

end PseudoPrime.PrimeTestBounds.MillerRabin
