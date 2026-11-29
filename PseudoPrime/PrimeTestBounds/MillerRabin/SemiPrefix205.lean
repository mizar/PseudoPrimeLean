/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1953
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed61Count107
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Semiprime coverage at coefficient 0.16 through logarithm 20.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The logarithm of twice the budget-107 family size exceeds 9.5.
Check the reduced integer count with a rational logarithm enclosure. -/
private theorem double_count_log107 :
    (19 / 2 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily primeSeed61Primes.toFinset primeSeed61Weight 107).card : ℕ) : ℝ) := by
  rw [primeSeed61_card107]
  have hc : Analysis.rationalLogIntervalCheck 13362 14 24 (19 / 2) 10 = true := by
    decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The first shifted cell uses the existing scale-ten weights through 61,
their checked count at budget 107, and the correction at radius 8.184. -/
public theorem semi_bound_1953_to_205 :
    BoundOn SemiFactors (4 / 25) (1953 / 100) (41 / 2) := by
  exact BoundOn.semi_weighted (B := 61) (H := 107) (d := 10)
    (A := 8184 / 1000 + 328665 / 100000) (D := 19 / 2)
    primeSeed61Primes.toFinset primeSeed61Weight (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun r hr ↦ primeSeed61_labels.2.2 r (List.mem_toFinset.mp hr))
    (fun r hr ↦ (primeSeed61_prime_supply r (List.mem_toFinset.mp hr)).1)
    (fun r hr ↦ (primeSeed61_prime_supply r (List.mem_toFinset.mp hr)).2)
    (fun r hr ↦ primeSeed61_weight_bounds r (List.mem_toFinset.mp hr))
    (by linarith only [Real.log_two_lt_d9]) double_count_log107
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 67) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_8184 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- Join the first shifted cell to the nine initial semiprime cells. -/
public theorem semi_bound_eight_to_205 : BoundOn SemiFactors (4 / 25) 8 (41 / 2) := by
  exact semi_bound_eight_to_1953.join semi_bound_1953_to_205 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
