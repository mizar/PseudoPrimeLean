/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix205
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiScaleWeights
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiCountD10
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeReverse
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Shifted semiprime cells through logarithm 23.59 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The prime labels through the cutoff form the cell's weighted supply. -/
private def labels (B : ℕ) : List ℕ := primeSeed89Primes.filter (fun p ↦ p ≤ B)

/-- Transfer a table count at the selected prime cutoff to the product family. -/
private theorem family_card {B H C : ℕ} {w : ℕ → ℕ} {ws : List ℕ}
    (hn : (labels B).Nodup) (hw : ∀ p ∈ labels B, 0 < w p)
    (he : (labels B).reverse.map w = ws) (hc : weightedPrimeCount id ws H = C) :
    (weightedPrimeFamily (labels B).toFinset w H).card = C := by
  exact (weightedPrimeCount_reverse_eq_card w H (labels B) ws hn hw he).symm.trans hc

/-- A member of the selected supply is a prime in the underlying label list. -/
private theorem supply_mem {B p : ℕ} (hp : p ∈ (labels B).toFinset) :
    p ∈ primeSeed89Primes ∧ p ≤ B := by
  have h := List.mem_filter.mp (List.mem_toFinset.mp hp)
  exact ⟨h.1, of_decide_eq_true h.2⟩

/-- The checked count at cutoff 67 supplies the logarithmic lower bound. -/
private theorem double_log_67 :
    (97648 / 10000 : ℝ) ≤
      Real.log ((2 * (weightedPrimeFamily (labels 67).toFinset semiWeightD10 110).card :
        ℕ) : ℝ) := by
  rw [family_card (B := 67) (w := semiWeightD10) (by decide) (by decide)
    (by decide) semi_count_67_110,
    show 2 * 8705 = 17410 by decide]
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 17410 15 24 (97648 / 10000) 12 = true by
        decide +kernel)).1

/-- Shifted local cutoff 67 and the checked weighted supply give coefficient 0.16. -/
private theorem cell_67 : BoundOn SemiFactors (4 / 25) (2050 / 100) (2150 / 100) := by
  exact BoundOn.semi_weighted (B := 67) (H := 110) (d := 10)
    (A := 8425 / 1000 + 333343 / 100000) (D := 97648 / 10000)
    (labels 67).toFinset semiWeightD10 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ labels 67, 1 ≤ semiWeightD10 q by decide)
      p (List.mem_toFinset.mp hp))
    (fun p hp ↦ (primeSeed89_prime_supply p (supply_mem hp).1).1)
    (fun _ hp ↦ (supply_mem hp).2)
    (fun _ hp ↦ semiWeightD10_log (supply_mem hp).1)
    (by linarith only [Real.log_two_lt_d9]) double_log_67
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 71) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_8425 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The checked count at cutoff 71 supplies the logarithmic lower bound. -/
private theorem double_log_71 :
    (99424 / 10000 : ℝ) ≤
      Real.log ((2 * (weightedPrimeFamily (labels 71).toFinset semiWeightD10 112).card :
        ℕ) : ℝ) := by
  rw [family_card (B := 71) (w := semiWeightD10) (by decide) (by decide)
    (by decide) semi_count_71_112,
    show 2 * 10397 = 20794 by decide]
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 20794 15 24 (99424 / 10000) 12 = true by
        decide +kernel)).1

/-- Shifted local cutoff 71 and the checked weighted supply give coefficient 0.16. -/
private theorem cell_71 : BoundOn SemiFactors (4 / 25) (2150 / 100) (2184 / 100) := by
  exact BoundOn.semi_weighted (B := 71) (H := 112) (d := 10)
    (A := 8543 / 1000 + 335569 / 100000) (D := 99424 / 10000)
    (labels 71).toFinset semiWeightD10 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ labels 71, 1 ≤ semiWeightD10 q by decide)
      p (List.mem_toFinset.mp hp))
    (fun p hp ↦ (primeSeed89_prime_supply p (supply_mem hp).1).1)
    (fun _ hp ↦ (supply_mem hp).2)
    (fun _ hp ↦ semiWeightD10_log (supply_mem hp).1)
    (by linarith only [Real.log_two_lt_d9]) double_log_71
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 73) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_8543 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The checked count at cutoff 73 supplies the logarithmic lower bound. -/
private theorem double_log_73 :
    (102426 / 10000 : ℝ) ≤
      Real.log ((2 * (weightedPrimeFamily (labels 73).toFinset semiWeightD10 116).card :
        ℕ) : ℝ) := by
  rw [family_card (B := 73) (w := semiWeightD10) (by decide) (by decide)
    (by decide) semi_count_73_116,
    show 2 * 14038 = 28076 by decide]
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 28076 15 24 (102426 / 10000) 12 = true by
        decide +kernel)).1

/-- Shifted local cutoff 73 and the checked weighted supply give coefficient 0.16. -/
private theorem cell_73 : BoundOn SemiFactors (4 / 25) (2184 / 100) (2254 / 100) := by
  exact BoundOn.semi_weighted (B := 73) (H := 116) (d := 10)
    (A := 8887 / 1000 + 341835 / 100000) (D := 102426 / 10000)
    (labels 73).toFinset semiWeightD10 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ labels 73, 1 ≤ semiWeightD10 q by decide)
      p (List.mem_toFinset.mp hp))
    (fun p hp ↦ (primeSeed89_prime_supply p (supply_mem hp).1).1)
    (fun _ hp ↦ (supply_mem hp).2)
    (fun _ hp ↦ semiWeightD10_log (supply_mem hp).1)
    (by linarith only [Real.log_two_lt_d9]) double_log_73
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 79) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_8887 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The checked count at cutoff 79 supplies the logarithmic lower bound. -/
private theorem double_log_79 :
    (104178 / 10000 : ℝ) ≤
      Real.log ((2 * (weightedPrimeFamily (labels 79).toFinset semiWeightD10 118).card :
        ℕ) : ℝ) := by
  rw [family_card (B := 79) (w := semiWeightD10) (by decide) (by decide)
    (by decide) semi_count_79_118,
    show 2 * 16725 = 33450 by decide]
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 33450 16 24 (104178 / 10000) 12 = true by
        decide +kernel)).1

/-- Shifted local cutoff 79 and the checked weighted supply give coefficient 0.16. -/
private theorem cell_79 : BoundOn SemiFactors (4 / 25) (2254 / 100) (2298 / 100) := by
  exact BoundOn.semi_weighted (B := 79) (H := 118) (d := 10)
    (A := 9109 / 1000 + 345713 / 100000) (D := 104178 / 10000)
    (labels 79).toFinset semiWeightD10 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ labels 79, 1 ≤ semiWeightD10 q by decide)
      p (List.mem_toFinset.mp hp))
    (fun p hp ↦ (primeSeed89_prime_supply p (supply_mem hp).1).1)
    (fun _ hp ↦ (supply_mem hp).2)
    (fun _ hp ↦ semiWeightD10_log (supply_mem hp).1)
    (by linarith only [Real.log_two_lt_d9]) double_log_79
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 83) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_9109 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The checked count at cutoff 83 supplies the logarithmic lower bound. -/
private theorem double_log_83 :
    (107113 / 10000 : ℝ) ≤
      Real.log ((2 * (weightedPrimeFamily (labels 83).toFinset semiWeightD10 122).card :
        ℕ) : ℝ) := by
  rw [family_card (B := 83) (w := semiWeightD10) (by decide) (by decide)
    (by decide) semi_count_83_122,
    show 2 * 22432 = 44864 by decide]
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using
    (Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 44864 16 24 (107113 / 10000) 12 = true by
        decide +kernel)).1

/-- Shifted local cutoff 83 and the checked weighted supply give coefficient 0.16. -/
private theorem cell_83 : BoundOn SemiFactors (4 / 25) (2298 / 100) (2359 / 100) := by
  exact BoundOn.semi_weighted (B := 83) (H := 122) (d := 10)
    (A := 9432 / 1000 + 351143 / 100000) (D := 107113 / 10000)
    (labels 83).toFinset semiWeightD10 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ labels 83, 1 ≤ semiWeightD10 q by decide)
      p (List.mem_toFinset.mp hp))
    (fun p hp ↦ (primeSeed89_prime_supply p (supply_mem hp).1).1)
    (fun _ hp ↦ (supply_mem hp).2)
    (fun _ hp ↦ semiWeightD10_log (supply_mem hp).1)
    (by linarith only [Real.log_two_lt_d9]) double_log_83
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 89) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_9432 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- Join the low cells and SP01 through SP06 at coefficient 0.16 for distinct semiprimes. -/
public theorem semi_bound_eight_to_2359 : BoundOn SemiFactors (4 / 25) 8 (2359 / 100) := by
  have h67 := semi_bound_eight_to_205.join cell_67 (by norm_num only)
  have h73 := (h67.join cell_71 le_rfl).join cell_73 le_rfl
  exact (h73.join cell_79 le_rfl).join cell_83 le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
