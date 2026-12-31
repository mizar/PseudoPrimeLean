/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterLowerRows56Block0
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterLowerRows56Block1
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterLowerRows56Block2
import all PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalRowSelection

/-! # Principal and Euler lower bounds at cutoff 56 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The combined lower weight rows at cutoff 56. -/
def quarterLowerRows56 : List (LowerRow 1000 1000000) :=
  quarterLowerRows56Block0 ++ quarterLowerRows56Block1 ++ quarterLowerRows56Block2

/-- All lower weight rows are certified by the independent block checks. -/
theorem quarter_lower_rows56_check : quarterLowerRows56.all LowerRow.check = true := by
  simp only [quarterLowerRows56, List.all_append, quarter_lower_rows56_block0_check,
    quarter_lower_rows56_block1_check, quarter_lower_rows56_block2_check, Bool.and_self]

/-- The certified Euler prefix restricted to the cutoff. -/
def quarterPrefix56 : Finset ℕ :=
  refinedEulerPrefixSet.filter (fun n ↦ n ≤ 56)

/-- The matching row for a prefix index, with a zero default. -/
def quarterLowerRow56 (n : ℕ) : LowerRow 1000 1000000 :=
  (quarterLowerRows56.find? (fun r ↦ r.b == n)).getD ⟨56, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Every prefix index selects a row with the matching index and cutoff. -/
theorem quarter_lower_rows56_select :
    ∀ n ∈ quarterPrefix56,
      quarterLowerRow56 n ∈ quarterLowerRows56 ∧
        (quarterLowerRow56 n).b = n ∧ (quarterLowerRow56 n).cut = 56 := by
  exact
    principal_prefix_lookup 56 quarterLowerRows56 LowerRow.b LowerRow.cut
      ⟨56, 0, 0, 0, 0, 0, 0, 0, 0⟩ (by decide +kernel) (by decide +kernel)

-- Kernel evaluation traverses the certified Euler-prefix rows and their rational values.
set_option maxRecDepth 4096 in
-- Exact rational reduction checks the finite row sum.
/-- The rational Euler prefix exceeds 1.7645. -/
theorem quarter_euler_rows56_sum :
    (3529 / 2000 : ℚ) < ∑ n ∈ quarterPrefix56, refinedEulerAtomLower n (refinedEulerData n) := by
  decide +kernel

set_option maxRecDepth 4096 in
-- Applying the finite prefix traverses the certified 193-row table.
/-- The Euler prefix through cutoff 56 exceeds 1.7645. -/
theorem quarter_euler_lower56_explicit :
    (3529 / 2000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 ⌊(56 : ℝ)⌋₊,
        ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
  have hsum :=
    refined_euler_prefix_sound quarterPrefix56 refinedEulerData
      (fun n hn ↦ refined_euler_prefix_check n (Finset.mem_filter.mp hn).1)
  have hrat := (Rat.cast_lt (K := ℝ)).mpr quarter_euler_rows56_sum
  simp only [Rat.cast_div, Rat.cast_ofNat] at hrat
  have hsub : quarterPrefix56 ⊆ Finset.Ioc 0 ⌊(56 : ℝ)⌋₊ := by
    intro n hn
    have h := quarter_lower_rows56_select n hn
    have hc := List.all_eq_true.mp quarter_lower_rows56_check _ h.1
    simp only [Nat.floor_ofNat, Finset.mem_Ioc]
    exact ⟨by simpa only [h.2.1] using (LowerRow.bounds _ hc).1, (Finset.mem_filter.mp hn).2⟩
  have hpos :
    ∀ n ∈ Finset.Ioc 0 ⌊(56 : ℝ)⌋₊,
      n ∉ quarterPrefix56 → 0 ≤ ArithmeticFunction.vonMangoldt n * refinedSixEulerWeight n := by
    intro n hn hnot
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (refined_six_euler_weight_nonneg_all n)
  exact hrat.le.trans (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hpos))

end PseudoPrime.PrimeTestBounds.MillerRabin
