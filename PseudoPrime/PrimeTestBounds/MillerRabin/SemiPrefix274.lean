/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftCorrections17
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiWeightedCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiCountThrough127
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Shifted semiprime cells at coefficient 0.17 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified count at budget 130 supplies a lower logarithm bound. -/
private theorem double_log_101 :
    (113405 / 10000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily (semiLabels127 101).toFinset semiWeight127 130).card : ℕ) : ℝ) := by
  rw [semi_card_101_130]
  have hc : Analysis.rationalLogIntervalCheck 84164 16 24
      (113405 / 10000) 20 = true := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The checked family and local shift at cutoff 101 give coefficient 0.17
for the semiprime cell from 24.5 through 25.1. -/
private theorem cell_101 : BoundOn SemiFactors (17 / 100) (2450 / 100) (2510 / 100) := by
  exact BoundOn.semi_weighted (B := 101) (H := 130) (d := 10)
    (A := 10147 / 1000 + 362359 / 100000) (D := 113405 / 10000)
    (semiLabels127 101).toFinset semiWeight127 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ semiLabels127 101, 1 ≤ semiWeight127 q by decide +kernel)
      p (List.mem_toFinset.mp hp))
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.2)
    (by linarith only [Real.log_two_lt_d9]) double_log_101
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 103) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_10147 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The certified count at budget 134 supplies a lower logarithm bound. -/
private theorem double_log_107 :
    (116734 / 10000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily (semiLabels127 107).toFinset semiWeight127 134).card : ℕ) : ℝ) := by
  rw [semi_card_107_134]
  have hc : Analysis.rationalLogIntervalCheck 117408 17 24
      (116734 / 10000) 20 = true := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The checked family and local shift at cutoff 107 give coefficient 0.17
for the semiprime cell from 25.1 through 25.76. -/
private theorem cell_107 : BoundOn SemiFactors (17 / 100) (2510 / 100) (2576 / 100) := by
  exact BoundOn.semi_weighted (B := 107) (H := 134) (d := 10)
    (A := 10439 / 1000 + 366656 / 100000) (D := 116734 / 10000)
    (semiLabels127 107).toFinset semiWeight127 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ semiLabels127 107, 1 ≤ semiWeight127 q by decide +kernel)
      p (List.mem_toFinset.mp hp))
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.2)
    (by linarith only [Real.log_two_lt_d9]) double_log_107
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 109) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_10439 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The certified count at budget 136 supplies a lower logarithm bound. -/
private theorem double_log_109 :
    (118404 / 10000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily (semiLabels127 109).toFinset semiWeight127 136).card : ℕ) : ℝ) := by
  rw [semi_card_109_136]
  have hc : Analysis.rationalLogIntervalCheck 138752 17 24
      (118404 / 10000) 20 = true := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The checked family and local shift at cutoff 109 give coefficient 0.17
for the semiprime cell from 25.76 through 26.15. -/
private theorem cell_109 : BoundOn SemiFactors (17 / 100) (2576 / 100) (2615 / 100) := by
  exact BoundOn.semi_weighted (B := 109) (H := 136) (d := 10)
    (A := 10629 / 1000 + 369372 / 100000) (D := 118404 / 10000)
    (semiLabels127 109).toFinset semiWeight127 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ semiLabels127 109, 1 ≤ semiWeight127 q by decide +kernel)
      p (List.mem_toFinset.mp hp))
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.2)
    (by linarith only [Real.log_two_lt_d9]) double_log_109
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 113) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_10629 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The certified count at budget 143 supplies a lower logarithm bound. -/
private theorem double_log_113 :
    (123084 / 10000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily (semiLabels127 113).toFinset semiWeight127 143).card : ℕ) : ℝ) := by
  rw [semi_card_113_143]
  have hc : Analysis.rationalLogIntervalCheck 221556 18 24
      (123084 / 10000) 20 = true := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The checked family and local shift at cutoff 113 give coefficient 0.17
for the semiprime cell from 26.15 through 27.34. -/
private theorem cell_113 : BoundOn SemiFactors (17 / 100) (2615 / 100) (2734 / 100) := by
  exact BoundOn.semi_weighted (B := 113) (H := 143) (d := 10)
    (A := 11268 / 1000 + 378083 / 100000) (D := 123084 / 10000)
    (semiLabels127 113).toFinset semiWeight127 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ semiLabels127 113, 1 ≤ semiWeight127 q by decide +kernel)
      p (List.mem_toFinset.mp hp))
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.2)
    (by linarith only [Real.log_two_lt_d9]) double_log_113
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 127) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_11268 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The certified count at budget 145 supplies a lower logarithm bound. -/
private theorem double_log_127 :
    (124701 / 10000 : ℝ) ≤ Real.log ((2 *
      (weightedPrimeFamily (semiLabels127 127).toFinset semiWeight127 145).card : ℕ) : ℝ) := by
  rw [semi_card_127_145]
  have hc : Analysis.rationalLogIntervalCheck 260434 18 24
      (124701 / 10000) 20 = true := by decide +kernel
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat, Nat.reduceMul] using
    (Analysis.rationalLogIntervalCheck_sound hc).1

/-- The checked family and local shift at cutoff 127 give coefficient 0.17
for the semiprime cell from 27.34 through 27.4. -/
private theorem cell_127 : BoundOn SemiFactors (17 / 100) (2734 / 100) (2740 / 100) := by
  exact BoundOn.semi_weighted (B := 127) (H := 145) (d := 10)
    (A := 11444 / 1000 + 380376 / 100000) (D := 124701 / 10000)
    (semiLabels127 127).toFinset semiWeight127 (by norm_num only) (by norm_num only)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
    (fun p hp ↦ (show ∀ q ∈ semiLabels127 127, 1 ≤ semiWeight127 q by decide +kernel)
      p (List.mem_toFinset.mp hp))
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.1)
    (fun _ hp ↦ (semi_supply127 (List.mem_toFinset.mp hp)).2.2)
    (by linarith only [Real.log_two_lt_d9]) double_log_127
    (fun hn ho hp hq hlt he hg hl ↦ semiprime_shift_cutoff (next := 131) hn ho hp hq hlt he hg
      (by norm_num only) local_correction_11444 hl (by norm_num only [Nat.cast_ofNat])
      (by decide +kernel))

/-- The five shifted cells and the lower prefix cover the semiprime class
at coefficient 0.17 throughout the closed interval [8, 27.4]. -/
public theorem semi_bound_eight_to_274 : BoundOn SemiFactors (17 / 100) 8 (137 / 5) := by
  have h101 := (semi_bound_eight_to_245.weaken (by norm_num only)).join cell_101 (by norm_num only)
  have h109 := (h101.join cell_107 le_rfl).join cell_109 le_rfl
  have h127 := (h109.join cell_113 le_rfl).join cell_127 le_rfl
  exact h127.restrict le_rfl (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
