/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FourPrimeBudget29
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The four prime labels for the scale-three weighted supply -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The four distinct prime labels of the scale-three supply. -/
def fourPrimeLabels : List ℕ :=
  [2, 3, 5, 7]

/-- Give a label its certified scaled logarithmic weight. The default outside
the listed labels is immaterial to the weighted family. -/
def fourPrimeWeight : ℕ → ℕ
  | 2 => 3
  | 3 => 4
  | 5 => 5
  | 7 => 6
  | _ => 1

/-- The supply consists of primes through seven with positive certified weights. -/
theorem four_prime_labels (r : ℕ) (hr : r ∈ fourPrimeLabels) :
    r.Prime ∧ r ≤ 7 ∧ 1 ≤ fourPrimeWeight r := by
  exact (show ∀ r ∈ fourPrimeLabels, r.Prime ∧ r ≤ 7 ∧ 1 ≤ fourPrimeWeight r by decide +kernel) r hr

private theorem log_3_upper : Real.log 3 ≤ (110 / 100 : ℝ) := by
  have hc : Analysis.rationalLogIntervalCheck 3 2 16 (109 / 100) (110 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).2

private theorem log_5_upper : Real.log 5 ≤ (162 / 100 : ℝ) := by
  have hc : Analysis.rationalLogIntervalCheck 5 3 16 (160 / 100) (162 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).2

private theorem log_7_upper : Real.log 7 ≤ (196 / 100 : ℝ) := by
  have hc : Analysis.rationalLogIntervalCheck 7 3 16 (194 / 100) (196 / 100) = true := by
    decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).2

/-- The certified weight divided by three is an upper bound for the logarithm
of each prime in the supply. -/
theorem four_prime_weight_log {r : ℕ} (hr : r ∈ fourPrimeLabels) :
    Real.log r ≤ (fourPrimeWeight r : ℝ) / 3 := by
  have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    simpa only [fourPrimeLabels, List.mem_cons, List.not_mem_nil, or_false] using hr
  rcases h with rfl | rfl | rfl | rfl
  all_goals norm_num only [fourPrimeWeight, Nat.cast_ofNat]
  · linarith only [Real.log_two_lt_d9]
  · linarith only [log_3_upper]
  · linarith only [log_5_upper]
  · linarith only [log_7_upper]

/-- The abstract family on the four labels has the count of the scale-three recurrence.
The equality is independent of the particular budget used by a certificate. -/
theorem four_prime_family_count (H : ℕ) :
    (weightedPrimeFamily fourPrimeLabels.toFinset fourPrimeWeight H).card =
      weightedPrimeCount id [3, 4, 5, 6] H := by
  exact
    (weightedPrimeCount_weights_eq_card fourPrimeWeight H fourPrimeLabels [3, 4, 5, 6] (by decide)
        (fun r hr ↦ four_prime_labels r hr |>.2.2) rfl).symm

end PseudoPrime.PrimeTestBounds.MillerRabin
