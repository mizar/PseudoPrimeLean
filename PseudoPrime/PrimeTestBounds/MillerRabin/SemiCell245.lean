/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiCountD20
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiScaleWeights
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The independent scale-twenty semiprime cell -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The scale-twenty weights at the supplied prime labels are positive. -/
private theorem weight20_pos : ∀ p ∈ primeSeed89Primes, 0 < semiWeightD20 p := by
  decide +kernel

/-- Transfer the verified recurrence output to the cardinality of the prime family. -/
private theorem weight20_card :
    (weightedPrimeFamily primeSeed89Primes.toFinset semiWeightD20 253).card = 32580 := by
  exact (weightedPrimeCount_reverse_eq_card semiWeightD20 253 primeSeed89Primes _
    primeSeed89_labels.1 weight20_pos (by decide +kernel)).symm.trans semi_count_89_253

/-- The doubled cardinality from the scale-twenty count gives the logarithm input. -/
private theorem double_count_log253 :
    (55423 / 5000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily primeSeed89Primes.toFinset semiWeightD20 253).card : ℕ) : ℝ) := by
  rw [weight20_card, show 2 * 32580 = 65160 by decide]
  have hc : Analysis.rationalLogIntervalCheck 65160 16 24 (55423 / 5000) 12 = true := by
    decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The independent scale-twenty cell gives coefficient 0.16 on [23.59, 24.5].
The local radius 9.847 permits a prime witness cutoff of 89. -/
public theorem semi_bound_2359_to_245 : BoundOn SemiFactors (4 / 25) (2359 / 100) (49 / 2) := by
  exact BoundOn.semi_weighted (B := 89) (H := 253) (d := 20)
    (A := 9847 / 1000 + 357779 / 100000) (D := 55423 / 5000)
    primeSeed89Primes.toFinset semiWeightD20 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun r hr ↦ weight20_pos r (List.mem_toFinset.mp hr))
    (fun r hr ↦ (primeSeed89_prime_supply r (List.mem_toFinset.mp hr)).1)
    (fun r hr ↦ (primeSeed89_prime_supply r (List.mem_toFinset.mp hr)).2)
    (fun _ hr ↦ semiWeightD20_log (List.mem_toFinset.mp hr))
    (by linarith only [Real.log_two_lt_d9]) double_count_log253
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 97) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_9847 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
