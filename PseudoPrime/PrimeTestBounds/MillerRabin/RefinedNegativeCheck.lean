/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePacked
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePacked
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeOrdinary
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeOrdinary
import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneSums
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedInputCertificate

/-! # Sparse certificate for unchanged negative parent intervals -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Index the signed convolution coefficients with the three leading zeros of the cells. -/
private def padded (j : ℕ) : ℤ :=
  if j < 3 then 0 else refinedSplineConvCoeff (j - 3)

/-- After the padding, translate a parent index back to its coefficient index. -/
private theorem padded_eq {start k : ℕ} (h : 3 ≤ start) :
    padded (start + k) = refinedSplineConvCoeff (start - 3 + k) := by
  rw [padded, ite_eq_right (not_lt_of_ge (h.trans (Nat.le_add_right _ _))), Nat.sub_add_comm h]

/-- The four padded coefficients give the Bernstein controls of each cell. -/
private theorem controls_eq (j : ℕ) : refinedBudgetControls padded j = refinedSplineControls j := by
  rw [refined_spline_controls_eq]
  rfl

/-- Calculate curvature and mass by endpoint differences and a signed sum. -/
private def ordinaryTotals (f : ℕ → ℤ) (sum : ℤ) (start count : ℕ) (s t : Bool) : ℤ × ℤ × ℤ :=
  let stop := start + count
  let v :=
    refinedBudgetSlope f stop - refinedBudgetSlope f start +
      (refinedBudgetSlope f (stop + 1) - refinedBudgetSlope f (start + 1))
  let m :=
    24 * sum - 23 * f start - 12 * f (start + 1) - f (start + 2) + 23 * f stop + 12 * f (stop + 1) +
      f (stop + 2)
  (128 ^ 2 * (|refinedClipFactor s| * refinedBudgetSign t) * v, 0,
    128 ^ 4 * (|refinedClipFactor s| * refinedBudgetSign s) * m)

/-- The four Bernstein weights telescope to endpoint corrections. -/
private theorem ordinary_weight_sum (f : ℕ → ℤ) (start count : ℕ) :
    (∑ k ∈ Finset.range count, refinedBudgetWeight f (start + k)) =
      24 * (∑ k ∈ Finset.range count, f (start + k)) - 23 * f start - 12 * f (start + 1) -
          f (start + 2) +
        23 * f (start + count) +
        12 * f (start + count + 1) +
        f (start + count + 2) := by
  simpa only [refinedBudgetWeight, Nat.add_zero, Nat.add_assoc] using
    mass_sum_shifts (fun k ↦ f (start + k)) count

/-- Only the low 66,560 digits are needed for the exceptional negative parents. -/
def refinedNegativeInput : ℕ :=
  computedSampleWord % (2 ^ 128) ^ 66560

/-- The candidate prefix agrees with the low digits of the spline convolution input. -/
theorem refined_negative_input_residue :
    refinedBinaryInput % (2 ^ 128) ^ 66560 = refinedNegativeInput :=
  congrArg (fun word : ℕ ↦ word % (2 ^ 128) ^ 66560) refined_computed_input_eq

public section

/-- Check that neither the parents nor the right join use any exceptional subdivision. -/
def refinedNegGridCheck (start count : ℕ) : Bool :=
  refinedGainCells.all (fun j ↦ decide (j < start ∨ start + count < j))

/-- The checked grid has exactly one subcell in each parent. -/
theorem refined_neg_grid_check {start count : ℕ} (h : refinedNegGridCheck start count = true)
    {k : ℕ} (hk : k ≤ count) : refinedAppendixDivisions (start + k) = 1 := by
  unfold refinedAppendixDivisions
  apply ite_eq_right
  intro hmem
  unfold refinedNegGridCheck at h
  have hr := List.all_eq_true.mp h _ (List.mem_toFinset.mp hmem)
  exact
    (of_decide_eq_true hr).elim (fun hl ↦ (Nat.not_lt_of_ge (Nat.le_add_right _ _)) hl)
      (fun hh ↦ (Nat.not_lt_of_ge (Nat.add_le_add_left hk _)) hh)

/-- Compute a regular interval from its six endpoint coefficients and its packed sum. -/
def refinedNegRegularNums (start count : ℕ) (s t : Bool) : ℤ × ℤ × ℤ :=
  ordinaryTotals (fun j ↦ refinedNegPackedCoeff (j - 3)) (refinedNegPackedSum (start - 3) count)
    start count s t

/-- The masks and grid check certify all three costs of an ordinary negative interval. -/
theorem refined_neg_regular_checked {start count : ℕ} {s t : Bool} (hStart : 3 ≤ start)
    (he : start - 3 + count + 4 ≤ 66562) (hn : count ≤ 4096)
    (hGrid : refinedNegGridCheck start count = true)
    (hCoeff : refinedNegCoeffMask (start - 3) (count + 4) = refinedNegSignMask s (count + 4))
    (hDelta : refinedNegDeltaMask (start - 3) (count + 1) = refinedNegSignMask t (count + 1)) :
    refinedNegBudgetSums start count =
      refinedNegDecode (refinedNegRegularNums start count s t) := by
  have hb (k : ℕ) (hk : k < count + 4) : start - 3 + k < 66562 :=
    (Nat.add_lt_add_left hk _).trans_le (by simpa only [Nat.add_assoc] using he)
  have hc (k : ℕ) (hk : k < count + 4) : 0 ≤ refinedBudgetSign s * padded (start + k) := by
    rw [padded_eq hStart]
    exact
      refined_neg_coeff_mask hCoeff (Nat.le_add_right _ _) (Nat.add_lt_add_left hk _)
        ((hb k hk).trans (by decide))
  have hδ (k : ℕ) (hk : k < count + 1) :
    0 ≤ refinedBudgetSign t * refinedBudgetDelta padded (start + k) := by
    have hnon :=
      refined_neg_delta_mask hDelta (Nat.le_add_right _ _) (Nat.add_lt_add_left hk (start - 3))
        ((Nat.add_lt_add_right
              (hb k (hk.trans (by exact Nat.add_lt_add_left (by decide : 1 < 4) count))) 2).trans
          (by decide))
    simp only [refinedBudgetDelta, Nat.add_assoc, padded_eq hStart] at ⊢
    simpa only [refinedBudgetSign, Nat.add_assoc] using hnon
  have hm :=
    refined_neg_packed_sum_eq (start := start - 3) (count := count)
      ((Nat.le_add_right _ _).trans he) hn
  have hm' :
    refinedNegPackedSum (start - 3) count = ∑ k ∈ Finset.range count, padded (start + k) := by
    simpa only [padded_eq hStart] using hm
  have hpoint (k : ℕ) (hk : k ≤ count + 2) :
    refinedNegPackedCoeff ((start + k) - 3) = padded (start + k) := by
    rw [Nat.sub_add_comm hStart, padded_eq hStart]
    exact
      refined_neg_packed_coeff_eq
        ((hb k (hk.trans_lt (Nat.add_lt_add_left (by decide : 2 < 4) _))).trans (by decide))
  rw [refined_neg_budget_sums_eq start count (refinedBudgetControls padded)
      (fun j _ _ ↦ controls_eq j),
    refined_neg_regular_nums padded start count s t (fun _ hk ↦ refined_neg_grid_check hGrid hk) hc
      hδ,
    ordinary_weight_sum, refinedNegRegularNums, hm']
  apply congrArg refinedNegDecode
  unfold ordinaryTotals refinedBudgetSlope
  have hz := hpoint 0 (Nat.zero_le _)
  rw [Nat.add_zero] at hz
  simp only [Nat.add_assoc, Nat.reduceAdd, hz,
    hpoint 1 ((by decide : 1 ≤ 2).trans (Nat.le_add_left 2 count)), hpoint 2 (Nat.le_add_left _ _),
    hpoint count (Nat.le_add_right _ _), hpoint (count + 1) (Nat.add_le_add_left (by decide) _),
    hpoint (count + 2) le_rfl]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
