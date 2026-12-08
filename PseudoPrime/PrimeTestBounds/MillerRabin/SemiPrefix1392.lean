/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1199
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNineCount90
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The semiprime cell with prime cutoff 23 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At budget 72 the doubled nine-prime family has logarithm at least 6.7286.
Use the checked count table and the rational logarithm enclosure for 836. -/
private theorem nine_prime_double_log :
    (33643 / 5000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily target028NinePrimes.toFinset target028NineWeight 72).card : ℕ) :
          ℝ) := by
  rw [quarter_nine90_family_card 72 (by decide)]
  rw [show 2 * quarterNine90Row.getD 72 0 = 836 by decide +kernel]
  have hc : Analysis.rationalLogIntervalCheck 836 10 24 (33643 / 5000) 7 = true := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- For a distinct semiprime with logarithm in [11.99, 13.92], the checked
nine-prime family at budget 72 and the local cutoff 23 give coefficient 0.16. -/
public theorem semi_bound_1199_to_1392 : BoundOn SemiFactors (4 / 25) (1199 / 100) (348 / 25) := by
  exact
    BoundOn.semi_weighted (B := 23) (H := 72) (d := 10) (A := 8032 / 1000) (D := 33643 / 5000)
      target028NinePrimes.toFinset target028NineWeight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ target028Nine_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (target028Nine_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (target028Nine_supply r (List.mem_toFinset.mp hr)).2.1)
      (fun r hr ↦ (target028Nine_supply r (List.mem_toFinset.mp hr)).2.2)
      (by linarith only [Real.log_two_lt_d9]) nine_prime_double_log
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p23
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- Join the first four semiprime cells at coefficient 0.16 up to logarithm 13.92. -/
public theorem semi_bound_eight_to_1392 : BoundOn SemiFactors (4 / 25) 8 (348 / 25) := by
  exact semi_bound_eight_to_1199.join semi_bound_1199_to_1392 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
