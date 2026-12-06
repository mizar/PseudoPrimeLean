/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixRationalCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks

/-! # Positive cell mass certificates with integer numerators -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The integer numerator for the absolute mass allowance of a positive cell. -/
def refinedPosMassNumerator (controls : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let (a, b, c, d) := controls
  |a| + |b| + |c| + |d|

/-- Restoring the common denominator gives the rational positive-cell cost. -/
theorem refined_pos_mass_numerator_eq (j : ℕ) :
    (refinedPosMassNumerator (refinedSplineControls j) : ℚ) /
      (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) = refinedPosMassRat j := by
  rcases h : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [refinedPosMassNumerator, refinedPosMassRat, h, Int.cast_add, Int.cast_abs]

/-- Accumulate positive mass numerators from the controls in a local coefficient window. -/
def refinedPosMassBlock (word square start count : ℕ) : ℤ :=
  let origin := start - 3
  let table := refinedCoeffWindow word square origin (count + 3)
  sumNegInt count fun k ↦ refinedPosMassNumerator (refinedLocalControls table origin (start + k))

/-- The integer block evaluates the rational mass sum of the same interval. -/
theorem refined_pos_mass_block_eq {word square : ℕ} (start count : ℕ)
    (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square) :
    (refinedPosMassBlock word square start count : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) =
      ∑ k ∈ Finset.range count, refinedPosMassRat (start + k) := by
  unfold refinedPosMassBlock
  dsimp only
  rw [sum_neg_int_cast_div]
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have h := Finset.mem_range.mp hk
  have hi : start + k ≤ start + (count - 1) := by omega
  have hn : count - 1 + 4 = count + 3 := by omega
  have hc := refined_local_controls_eq (Nat.le_add_right start k) hi hInput hSq
  rw [hn] at hc
  rw [hc]
  exact refined_pos_mass_numerator_eq _

/-- Add two adjacent positive mass certificates with the same denominator. -/
theorem refined_pos_mass_join {start m n : ℕ} {a b : ℤ}
    (hLeft : (∑ k ∈ Finset.range m, refinedPosMassRat (start + k)) =
      (a : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2))
    (hRight : (∑ k ∈ Finset.range n, refinedPosMassRat (start + m + k)) =
      (b : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2)) :
    (∑ k ∈ Finset.range (m + n), refinedPosMassRat (start + k)) =
      ((a + b : ℤ) : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  rw [Finset.sum_range_add, hLeft]
  simp only [← Nat.add_assoc, hRight, Int.cast_add, add_div]

end PseudoPrime.PrimeTestBounds.MillerRabin
