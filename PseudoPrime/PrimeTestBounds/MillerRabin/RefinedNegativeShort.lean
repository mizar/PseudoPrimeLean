/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePacked
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCheck
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeOrdinary
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedWindows
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignChecks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientReads
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow

/-! # Short convolution windows for ordinary negative intervals -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For exceptional parents the count plus four entries include both the
leading coefficients and the right join. Transfer the full cost identity. -/
private theorem checked_neg_budget (start count : ℕ) :
    refinedNegBudgetSums start count =
      refinedNegDecode
        (refinedNegIntBlock start count
          (refinedLocalControls (checkedCoeffTable (start - 3) (count + 4)) (start - 3))) := by
  rw [← checked_coeff_table_eq]
  exact refined_neg_budget_of_window start count rfl rfl

/-- Read one signed coefficient, removing the guard in the integers. -/
private noncomputable def lowCoeff (j : ℕ) : ℤ :=
  (coefficientWindow j 1 : ℤ) - 2 ^ 127

/-- Each local endpoint read gives the same signed digit as the original word. -/
private theorem coeff_low (j : ℕ) : refinedNegPackedCoeff j = lowCoeff j := by
  rw [lowCoeff, ← coefficient_window_eq, refinedDigitWindow, pow_one]
  rfl

/-- Read the sum by reducing the short guarded window and removing its bias. -/
private noncomputable def lowSum (j n : ℕ) : ℤ :=
  let digits := coefficientWindow j n
  (((digits % (2 ^ 128 - 1) : ℕ) : ℤ) - (n : ℤ) * (2 ^ 127 - 2 ^ 114)) % (2 ^ 128 - 1) -
    (n : ℤ) * 2 ^ 114

/-- Truncating the word with a bit mask selects exactly the requested digits. -/
private theorem sum_low (j n : ℕ) : lowSum j n = refinedNegPackedSum j n := by
  rw [lowSum, ← coefficient_window_eq, refinedDigitWindow, refinedNegPackedSum,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]

/-- Split off at most 1024 digits at each step. Three splits suffice for the
4096-cell limit. Decode each piece before adding the signed values. -/
private noncomputable def splitSum : ℕ → ℕ → ℕ → ℤ
  | 0, j, n => lowSum j n
  | k + 1, j, n => lowSum j (min 1024 n) + splitSum k (j + min 1024 n) (n - min 1024 n)

/-- Add the decoded sums over adjacent subintervals. Every individual
residue is interpreted within its certified non-wrapping range. -/
private theorem split_sum_eq (k j n : ℕ) (he : j + n ≤ 66562) (hn : n ≤ 4096) :
    splitSum k j n = ∑ i ∈ Finset.range n, refinedSplineConvCoeff (j + i) := by
  induction k generalizing j n with
  | zero => exact (sum_low j n).trans (refined_neg_packed_sum_eq he hn)
  | succ k ih =>
    have hm := min_le_right 1024 n
    have ht : j + min 1024 n + (n - min 1024 n) ≤ 66562 := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hm]
      exact he
    rw [splitSum, sum_low,
      refined_neg_packed_sum_eq ((Nat.add_le_add_left hm j).trans he) (hm.trans hn),
      ih _ _ ht ((Nat.sub_le _ _).trans hn)]
    simp only [Nat.add_assoc, ← Finset.sum_range_add, Nat.add_sub_of_le hm]

/-- Apply the original boundary corrections to six endpoints and four short sums. -/
private noncomputable def lowTotals (start count : ℕ) (s t : Bool) : ℤ × ℤ × ℤ :=
  ordinaryTotals (fun j ↦ lowCoeff (j - 3)) (splitSum 3 (start - 3) count) start count s t

/-- The smaller windows preserve the endpoint and sum formulas exactly. -/
private theorem totals_low {start count : ℕ} (s t : Bool) (he : start - 3 + count ≤ 66562)
    (hn : count ≤ 4096) : refinedNegRegularNums start count s t = lowTotals start count s t := by
  rw [refinedNegRegularNums, lowTotals, refined_neg_packed_sum_eq he hn, split_sum_eq 3 _ _ he hn]
  simp only [coeff_low]

/-- Check the grid, both masks and the three numerators of an ordinary run.
The right join needs additional digits, so the masks allow a fifth window. -/
public noncomputable def refinedNegShortCheck (a n : ℕ) (s t : Bool) (v : ℤ × ℤ × ℤ) : Bool :=
  decide
    (3 ≤ a ∧
      a - 3 + n + 4 ≤ 66560 ∧
      n ≤ 4096 ∧
      refinedNegGridCheck a n = true ∧
      laneGroupCheck coefficientWindow s 5 (a - 3) (n + 4) = true ∧
      laneGroupCheck differenceWindow t 5 (a - 3 + 2) (n + 1) = true ∧ lowTotals a n s t = v)

/-- Passing the short checks gives both original masks and the same decoded costs. -/
public theorem refined_neg_short_checked {a n : ℕ} (s t : Bool) {v : ℤ × ℤ × ℤ}
    (h : refinedNegShortCheck a n s t v = true) :
    refinedNegBudgetSums a n = refinedNegDecode v := by
  unfold refinedNegShortCheck at h
  obtain ⟨ha, he, hn, hg, hc, hd, hv⟩ := of_decide_eq_true h
  have h₁ := lane_group_checked coefficient_window_eq s 5 hc
  have h₂ := lane_group_checked difference_window_eq t 5 hd
  have he' : a - 3 + n + 4 ≤ 66562 := he.trans (by decide)
  have h₃ := (totals_low s t ((Nat.le_add_right _ 4).trans he') hn).trans hv
  exact
    (refined_neg_regular_checked (s := s) (t := t) ha he' hn hg h₁ h₂).trans
      (congrArg refinedNegDecode h₃)

end PseudoPrime.PrimeTestBounds.MillerRabin
