/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareFirst
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed19Count58
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Additional low semiprime cells using the first two seed tables -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The doubled count at budget 49 has the indicated certified lower logarithm. -/
private theorem six_prime_double_log :
    (49836 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily quarterFirstPrimes.toFinset primeSeed19Weight 49).card : ℕ) :
          ℝ) := by
  rw [quarterFirst_family_card49]
  have hc : Analysis.rationalLogIntervalCheck 146 8 24 (49836 / 10000) 5 = true := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.reduceMul, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The doubled count at budget 58 has the indicated certified lower logarithm. -/
private theorem eight_prime_double_log :
    (57557 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily primeSeed19Primes.toFinset primeSeed19Weight 58).card : ℕ) :
          ℝ) := by
  rw [primeSeed19_card58]
  have hc : Analysis.rationalLogIntervalCheck 316 9 24 (57557 / 10000) 6 = true := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.reduceMul, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The six-prime supply and cutoff 13 certify coefficient four twenty-fifths
for semiprimes from logarithm 9.02 through 10.90. -/
theorem semi_bound_902_to_1090 : BoundOn SemiFactors (4 / 25) (451 / 50) (109 / 10) := by
  have hs : ∀ r ∈ quarterFirstPrimes.toFinset, r ∈ primeSeed19Primes := fun _ hr ↦
    List.mem_of_mem_take (List.mem_toFinset.mp hr)
  exact
    BoundOn.semi_weighted (B := 13) (H := 49) (d := 10) (A := 6293 / 1000) (D := 49836 / 10000)
      quarterFirstPrimes.toFinset primeSeed19Weight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ quarterFirst_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (prime_seed19_prime_supply r (hs r hr)).1) (by decide +kernel)
      (fun r hr ↦ prime_seed19_weight_bounds r (hs r hr)) (by linarith only [Real.log_two_lt_d9])
      six_prime_double_log semiprime_pointwise_13

/-- The eight-prime supply and cutoff 19 certify coefficient four twenty-fifths
for semiprimes from logarithm 10.90 through 11.99. -/
theorem semi_bound_1090_to_1199 : BoundOn SemiFactors (4 / 25) (109 / 10) (1199 / 100) := by
  exact
    BoundOn.semi_weighted (B := 19) (H := 58) (d := 10) (A := 181 / 25) (D := 57557 / 10000)
      primeSeed19Primes.toFinset primeSeed19Weight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ primeSeed19_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (prime_seed19_prime_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (prime_seed19_prime_supply r (List.mem_toFinset.mp hr)).2)
      (fun r hr ↦ prime_seed19_weight_bounds r (List.mem_toFinset.mp hr))
      (by linarith only [Real.log_two_lt_d9]) eight_prime_double_log semiprime_pointwise_19

/-- Combine the first three semiprime cells from logarithm eight through 11.99. -/
theorem semi_bound_eight_to_1199 : BoundOn SemiFactors (4 / 25) 8 (1199 / 100) := by
  exact
    (semi_bound_eight_to_902.join semi_bound_902_to_1090 le_rfl).join semi_bound_1090_to_1199 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
