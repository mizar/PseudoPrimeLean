/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000

/-! # Euler lower bound at cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- This set of small prime powers supplies the Euler lower bound. -/
private def eulerSupport : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37}

-- Check the rational entries separately from the transfer to the real sum.
/-- The already certified Euler atoms give a lower rational sum of 1.5992. -/
private theorem euler40_sum :
    (15992 / 10000 : ℚ) ≤ ∑ k ∈ eulerSupport, refinedEulerAtomLower k (refinedEulerData k) := by
  decide +kernel

/-- The certified small prime powers give the required finite Euler lower bound. -/
public theorem uniform_euler_lower40 :
    (15992 / 10000 : ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 40, ArithmeticFunction.vonMangoldt k * refinedSixEulerWeight k := by
  have hc : eulerSupport ⊆ refinedEulerPrefixSet := by decide +kernel
  have hs :=
    refined_euler_prefix_sound eulerSupport refinedEulerData
      (fun k hk ↦ refined_euler_prefix_check k (hc hk))
  have hsub : eulerSupport ⊆ Finset.Ioc 0 40 := by decide +kernel
  have hsum :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦
        mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := k))
          (refined_six_euler_weight_nonneg_all k))
  have hr := (Rat.cast_le (K := ℝ)).mpr euler40_sum
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  exact hr.trans (hs.trans hsum)

end PseudoPrime.PrimeTestBounds.MillerRabin
