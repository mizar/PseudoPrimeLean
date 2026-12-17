/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.SmallPointwiseBounds
import PseudoPrime.Analysis.NumericalLogBounds

/-! # FixedShort witnesses up to log height 24.5 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For inputs below log height eight use the two-or-three classification.
The exceptional interval starts at 2047, where the quadratic floor exceeds three. -/
theorem fixedShort_below_eight {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hl : Real.log n ≤ 8) : HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  have hN : n < 3000 := lt_of_not_ge fun h ↦ (Analysis.eight_lt_log_level h).not_ge hl
  have hw : HasRejectingPrime n (smallIntervalBound n) := exists_prime_smallInterval hn ho hc hN
  apply hw.mono
  unfold smallIntervalBound fixedShortCutoff
  split
  · exact le_max_left _ _
  next h =>
    have hp : (2047 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt h
    have he :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 2047 11 10 7 8 = true from by decide +kernel)).1
    norm_num only [Rat.cast_ofNat] at he
    have ht := he.trans (Real.log_le_log (by norm_num only) hp)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    nlinarith only [ht]

/-- Under GRH, odd composites through log height 24.5 have a prime witness
at the corrected cutoff. Above eight the coefficient floor is sufficient. -/
theorem fixedShort_to_245 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hl : Real.log n ≤ 24.5) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  rcases le_total (Real.log n) 8 with h | h
  · exact fixedShort_below_eight hn ho hc h
  have hw :=
    bound_eight_to_245 n hn ho hc trivial hg (by simpa only [Rat.cast_ofNat] using h)
      (by
        norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [hl])
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hw
  refine (hw.mono (le_max_right 2 _)).fixedShort ?_
  exact le_trans (by norm_num only) (le_max_left _ _)

end PseudoPrime.PrimeTestBounds.MillerRabin
