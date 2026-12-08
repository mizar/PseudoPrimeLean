/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1640
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed43Checks
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed43Count133
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The final two low semiprime cells at coefficient 0.16 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Transfer the scalar weight count to the corresponding family cardinality. -/
private theorem seed43_card {H C : ℕ} (h : weightedPrimeCount id primeSeed43Weights H = C) :
    (weightedPrimeFamily primeSeed43Primes.toFinset primeSeed43Weight H).card = C := by
  exact
    (weightedPrimeCount_weights_eq_card primeSeed43Weight H primeSeed43Primes primeSeed43Weights
          primeSeed43_labels.1 primeSeed43_labels.2.2 primeSeed43_labels.2.1).symm.trans
      h

/-- The certificate for the doubled family count gives the logarithmic budget at 92. -/
private theorem seed43_double_log_92 :
    (83289 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily primeSeed43Primes.toFinset primeSeed43Weight 92).card : ℕ) :
          ℝ) := by
  rw [seed43_card primeSeed43_count_92]
  rw [show 2 * 2071 = 4142 by decide]
  have hc : Analysis.rationalLogIntervalCheck 4142 12 24 (83289 / 10000) 10 = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The fourteen-prime family and local cutoff 43 give coefficient 0.16 on this cell. -/
private theorem semi_cell_43 : BoundOn SemiFactors (4 / 25) (1640 / 100) (1821 / 100) := by
  exact
    BoundOn.semi_weighted (B := 43) (H := 92) (d := 10) (A := 9902 / 1000) (D := 83289 / 10000)
      primeSeed43Primes.toFinset primeSeed43Weight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ primeSeed43_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (primeSeed43_prime_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (primeSeed43_prime_supply r (List.mem_toFinset.mp hr)).2.trans (by decide))
      (fun r hr ↦ primeSeed43_weight_bounds r (List.mem_toFinset.mp hr))
      (by linarith only [Real.log_two_lt_d9]) seed43_double_log_92
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p43
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- The certificate for the doubled family count gives the logarithmic budget at 102. -/
private theorem seed43_double_log_102 :
    (89205 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily primeSeed43Primes.toFinset primeSeed43Weight 102).card : ℕ) :
          ℝ) := by
  rw [seed43_card primeSeed43_count_102]
  rw [show 2 * 3742 = 7484 by decide]
  have hc : Analysis.rationalLogIntervalCheck 7484 13 24 (89205 / 10000) 10 = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The fourteen-prime family and local cutoff 53 give coefficient 0.16 on this cell. -/
private theorem semi_cell_53 : BoundOn SemiFactors (4 / 25) (1821 / 100) (1953 / 100) := by
  exact
    BoundOn.semi_weighted (B := 53) (H := 102) (d := 10) (A := 10907 / 1000) (D := 89205 / 10000)
      primeSeed43Primes.toFinset primeSeed43Weight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ primeSeed43_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (primeSeed43_prime_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (primeSeed43_prime_supply r (List.mem_toFinset.mp hr)).2.trans (by decide))
      (fun r hr ↦ primeSeed43_weight_bounds r (List.mem_toFinset.mp hr))
      (by linarith only [Real.log_two_lt_d9]) seed43_double_log_102
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p53
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- The nine low cells cover distinct semiprimes from logarithm 8 through 19.53. -/
public theorem semi_bound_eight_to_1953 : BoundOn SemiFactors (4 / 25) 8 (1953 / 100) := by
  exact (semi_bound_eight_to_1640.join semi_cell_43 le_rfl).join semi_cell_53 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
