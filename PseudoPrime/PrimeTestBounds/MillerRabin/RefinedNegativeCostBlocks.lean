/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts

/-! # Compose integer certificates for consecutive negative spline cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Accumulate an integer cost over the indices of a finite block. -/
private def sumNegInt (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range n).foldl (fun acc k ↦ acc + f k) 0

/-- The executable fold computes the corresponding finite sum. -/
private theorem sum_neg_int_eq (n : ℕ) (f : ℕ → ℤ) : sumNegInt n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rw [sumNegInt, List.range_zero, List.foldl_nil, Finset.sum_range_zero]
  | succ n
    ih =>
    rw [sumNegInt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change sumNegInt n f + f n = _
    rw [ih, Finset.sum_range_succ]

/-- A common denominator can be applied once after the integer fold. -/
private theorem sum_neg_int_cast_div (n : ℕ) (f : ℕ → ℤ) (d : ℚ) :
    (sumNegInt n f : ℚ) / d = ∑ k ∈ Finset.range n, (f k : ℚ) / d := by
  rw [sum_neg_int_eq, Int.cast_sum, Finset.sum_div]

/-- The curvature contribution of one complete negative parent cell. -/
def refinedNegParentCostRat (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCostRat j k

/-- Include the jumps within a parent and the jump from that parent to the next one. -/
def refinedNegParentJumpRat (j : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (refinedAppendixDivisions j - 1),
      |(refinedNegSlopesRat j k).2 - (refinedNegSlopesRat j (k + 1)).1|) +
    |(refinedNegSlopesRat j (refinedAppendixDivisions j - 1)).2 - (refinedNegSlopesRat (j + 1) 0).1|

/-- The absolute mass contribution of one complete negative parent cell. -/
def refinedNegParentMassRat (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassRat j k

/-- Sum all negative checks in a local block using a common integer scale for jumps. -/
def refinedNegIntBlock (start count : ℕ) (controls : ℕ → ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let check (j k : ℕ) := refinedNegCommonNumerators (controls j) j k
  let slope (j k : ℕ) := (check j k).2.1
  let curv (j : ℕ) := sumNegInt (refinedAppendixDivisions j) (fun k ↦ (check j k).1)
  let jump (j : ℕ) :=
    (sumNegInt (refinedAppendixDivisions j - 1) (fun k ↦ |(slope j k).2 - (slope j (k + 1)).1|)) +
      |(slope j (refinedAppendixDivisions j - 1)).2 - (slope (j + 1) 0).1|
  let mass (j : ℕ) := sumNegInt (refinedAppendixDivisions j) (fun k ↦ (check j k).2.2)
  (sumNegInt count (fun j ↦ curv (start + j)), sumNegInt count (fun j ↦ jump (start + j)),
    sumNegInt count (fun j ↦ mass (start + j)))

/-- Dividing once after the integer sums yields the exact rational block totals. -/
theorem refined_neg_int_block_eq (start count : ℕ) (controls : ℕ → ℤ × ℤ × ℤ × ℤ)
    (hControls : ∀ j, start ≤ j → j ≤ start + count → controls j = refinedSplineControls j) :
    let m := refinedNegIntBlock start count controls
    ((m.1 : ℚ) / refinedNegSlopeDen, (m.2.1 : ℚ) / refinedNegSlopeDen,
        (m.2.2 : ℚ) / refinedNegMassDen) =
      (∑ j ∈ Finset.range count, refinedNegParentCostRat (start + j),
        ∑ j ∈ Finset.range count, refinedNegParentJumpRat (start + j),
        ∑ j ∈ Finset.range count, refinedNegParentMassRat (start + j)) := by
  have hCost (j k : ℕ) (hj : start ≤ j) (he : j ≤ start + count) :
      let v := refinedNegCommonNumerators (controls j) j k
      (refinedNegCostRat j k, refinedNegSlopesRat j k, refinedNegMassRat j k) =
      ((v.1 : ℚ) / refinedNegSlopeDen,
        ((v.2.1.1 : ℚ) / refinedNegSlopeDen, (v.2.1.2 : ℚ) / refinedNegSlopeDen),
        (v.2.2 : ℚ) / refinedNegMassDen) := by
    rw [hControls j hj he]
    exact refined_neg_common_cost_eq j k
  have hCurv (j k : ℕ) (hj : start ≤ j) (he : j ≤ start + count) :
    refinedNegCostRat j k =
      ((refinedNegCommonNumerators (controls j) j k).1 : ℚ) / refinedNegSlopeDen :=
    congrArg Prod.fst (hCost j k hj he)
  have hLeft (j k : ℕ) (hj : start ≤ j) (he : j ≤ start + count) :
    (refinedNegSlopesRat j k).1 =
      ((refinedNegCommonNumerators (controls j) j k).2.1.1 : ℚ) / refinedNegSlopeDen :=
    congrArg (fun v ↦ v.2.1.1) (hCost j k hj he)
  have hRight (j k : ℕ) (hj : start ≤ j) (he : j ≤ start + count) :
    (refinedNegSlopesRat j k).2 =
      ((refinedNegCommonNumerators (controls j) j k).2.1.2 : ℚ) / refinedNegSlopeDen :=
    congrArg (fun v ↦ v.2.1.2) (hCost j k hj he)
  have hMass (j k : ℕ) (hj : start ≤ j) (he : j ≤ start + count) :
    refinedNegMassRat j k =
      ((refinedNegCommonNumerators (controls j) j k).2.2 : ℚ) / refinedNegMassDen :=
    congrArg (fun v ↦ v.2.2) (hCost j k hj he)
  unfold refinedNegIntBlock
  dsimp only
  simp only [sum_neg_int_cast_div, Int.cast_add, add_div]
  refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ ?_)
  · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have h := Finset.mem_range.mp hj
    unfold refinedNegParentCostRat
    exact Finset.sum_congr rfl (fun k _ ↦ (hCurv (start + j) k (by omega) (by omega)).symm)
  · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have h := Finset.mem_range.mp hj
    unfold refinedNegParentJumpRat
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [← refined_neg_jump_common]
      exact
        congrArg₂ (fun x y : ℚ ↦ |x - y|) (hRight (start + j) k (by omega) (by omega)).symm
          (hLeft (start + j) (k + 1) (by omega) (by omega)).symm
    · rw [← refined_neg_jump_common]
      exact
        congrArg₂ (fun x y : ℚ ↦ |x - y|) (hRight (start + j) _ (by omega) (by omega)).symm
          (hLeft (start + j + 1) 0 (by omega) (by omega)).symm
  · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have h := Finset.mem_range.mp hj
    unfold refinedNegParentMassRat
    exact Finset.sum_congr rfl (fun k _ ↦ (hMass (start + j) k (by omega) (by omega)).symm)

/-- The three rational budgets contributed by a contiguous range of complete negative parents. -/
def refinedNegBudgetSums (start count : ℕ) : ℚ × ℚ × ℚ :=
  (∑ j ∈ Finset.range count, refinedNegParentCostRat (start + j),
    ∑ j ∈ Finset.range count, refinedNegParentJumpRat (start + j),
    ∑ j ∈ Finset.range count, refinedNegParentMassRat (start + j))

/-- Convert the three integer numerators into their exact rational budgets. -/
def refinedNegDecode (v : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  ((v.1 : ℚ) / refinedNegSlopeDen, (v.2.1 : ℚ) / refinedNegSlopeDen,
    (v.2.2 : ℚ) / refinedNegMassDen)

/-- The rational totals are additive across adjacent parent intervals. -/
private theorem refined_neg_budget_sums_add (start m n : ℕ) :
    refinedNegBudgetSums start (m + n) =
      let l := refinedNegBudgetSums start m
      let r := refinedNegBudgetSums (start + m) n
      (l.1 + r.1, l.2.1 + r.2.1, l.2.2 + r.2.2) := by
  simp only [refinedNegBudgetSums, Finset.sum_range_add, Nat.add_assoc]

/-- Two adjacent integer certificates combine to cover their union. -/
theorem refined_neg_budget_join {start m n : ℕ} {a b : ℤ × ℤ × ℤ}
    (hLeft : refinedNegBudgetSums start m = refinedNegDecode a)
    (hRight : refinedNegBudgetSums (start + m) n = refinedNegDecode b) :
    refinedNegBudgetSums start (m + n) =
      refinedNegDecode (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
  rw [refined_neg_budget_sums_add, hLeft, hRight]
  simp only [refinedNegDecode, Int.cast_add, add_div]

/-- Checked control rows give the decoded integer totals for the requested interval. -/
theorem refined_neg_budget_sums_eq (start count : ℕ) (controls : ℕ → ℤ × ℤ × ℤ × ℤ)
    (hControls : ∀ j, start ≤ j → j ≤ start + count → controls j = refinedSplineControls j) :
    refinedNegBudgetSums start count = refinedNegDecode (refinedNegIntBlock start count controls) :=
  (refined_neg_int_block_eq start count controls hControls).symm

end PseudoPrime.PrimeTestBounds.MillerRabin
