/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

import PseudoPrime.Analysis.LogTaylorBounds

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareSecond
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNineCount90

/-! # Extended square-factor certificate -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A prime-square divisor with base at most 2292 gives a prime rejecting
witness through 23. -/
theorem square_witness_23_le2292 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) (hp2292 : p ≤ 2292) : HasRejectingPrime n 23 := by
  by_cases hp390 : p ≤ 390
  · exact square_witness_23_le390 hn ho hp hdiv hp390
  · have hp391 : 391 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hp390)
    have h391 :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck 391 9 32 (59 / 10) 6 = true from by
            decide +kernel)).1
    norm_num only [Rat.cast_ofNat, Rat.cast_div] at h391
    have hlogp := Real.log_le_log (by norm_num only : (0 : ℝ) < 391) (Nat.cast_le.mpr hp391)
    have hbudget : Real.log 2 + ((90 : ℕ) : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9, h391, hlogp]
    exact
      square_witness_of_family (H := 90) (count := 1146) hn ho hp hdiv target028Nine_supply
        target028Nine_labels.2.2 hbudget (quarter_nine90_family_card 90 (by decide)) hp2292

end PseudoPrime.PrimeTestBounds.MillerRabin
