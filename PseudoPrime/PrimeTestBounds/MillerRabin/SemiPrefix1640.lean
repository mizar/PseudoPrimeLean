/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1392
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterElevenCount
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Semiprime cells at budget 73 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked eleven-prime family has doubled cardinality 1062 at budget 73. -/
private theorem eleven_prime_double_log :
    (69679 / 10000 : ℝ) ≤
      Real.log
        ((2 * (weightedPrimeFamily target028ElevenPrimes.toFinset target028ElevenWeight 73).card :
            ℕ) :
          ℝ) := by
  rw [quarter_eleven_family_card 73 (by decide)]
  rw [show 2 * quarterElevenRow.getD 73 0 = 1062 by decide +kernel]
  have hc : Analysis.rationalLogIntervalCheck 1062 11 24 (69679 / 10000) 7 = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The budget-73 family and local prime cutoff 31 give coefficient 0.16 on this cell. -/
private theorem semi_cell_31 : BoundOn SemiFactors (4 / 25) (1392 / 100) (1521 / 100) := by
  exact
    BoundOn.semi_weighted (B := 31) (H := 73) (d := 10) (A := 8934 / 1000) (D := 69679 / 10000)
      target028ElevenPrimes.toFinset target028ElevenWeight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ target028Eleven_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.1.trans (by decide))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.2)
      (by linarith only [Real.log_two_lt_d9]) eleven_prime_double_log
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p31
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- The budget-73 family and local prime cutoff 37 give coefficient 0.16 on this cell. -/
private theorem semi_cell_37 : BoundOn SemiFactors (4 / 25) (1521 / 100) (1601 / 100) := by
  exact
    BoundOn.semi_weighted (B := 37) (H := 73) (d := 10) (A := 9339 / 1000) (D := 69679 / 10000)
      target028ElevenPrimes.toFinset target028ElevenWeight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ target028Eleven_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.1.trans (by decide))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.2)
      (by linarith only [Real.log_two_lt_d9]) eleven_prime_double_log
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p37
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- The budget-73 family and local prime cutoff 41 give coefficient 0.16 on this cell. -/
private theorem semi_cell_41 : BoundOn SemiFactors (4 / 25) (1601 / 100) (1640 / 100) := by
  exact
    BoundOn.semi_weighted (B := 41) (H := 73) (d := 10) (A := 9532 / 1000) (D := 69679 / 10000)
      target028ElevenPrimes.toFinset target028ElevenWeight (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (fun r hr ↦ target028Eleven_labels.2.2 r (List.mem_toFinset.mp hr))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).1)
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.1.trans (by decide))
      (fun r hr ↦ (target028Eleven_supply r (List.mem_toFinset.mp hr)).2.2)
      (by linarith only [Real.log_two_lt_d9]) eleven_prime_double_log
      (fun hn ho hp hq hlt he hg hqA ↦
        semiprime_tight_profile hn ho hp hq hlt he hg .p41
          (by
            simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
              Rat.cast_ofNat] using hqA)
          (by decide +kernel))

/-- The first seven cells cover distinct semiprimes from logarithm 8 through 16.40. -/
public theorem semi_bound_eight_to_1640 : BoundOn SemiFactors (4 / 25) 8 (1640 / 100) := by
  exact
    ((semi_bound_eight_to_1392.join semi_cell_31 (by norm_num only)).join semi_cell_37 le_rfl).join
      semi_cell_41 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
