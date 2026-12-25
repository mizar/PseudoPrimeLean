/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxCheck
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpacing
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Integer weights and short sums for the center table -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Add k values of f starting at b. The numerical tests use this recursion for
at most 100 entries or 55 whole groups, with the same indexing convention for both. -/
def centerPartial (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (centerPartial f b k) (f (Nat.add b k))

/-- Sum the first n terms of f by full groups of 100 and a final remainder.
The decomposition keeps both recursions short for the three grid sizes. -/
def centerSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  let q := Nat.div n 100
  Nat.add (centerPartial (fun j => centerPartial f (Nat.mul 100 j) 100) 0 q)
    (centerPartial f (Nat.mul 100 q) (Nat.mod n 100))

/-- Return the truncated lower weight at center i in trillionths.
The right endpoint adds 1000 billionths before taking the integer quotient. -/
def centerLowerWeight (i : ℕ) : ℕ :=
  Nat.div (2 * 10 ^ 21) (Nat.add (centerInteger i) 1000)

/-- Return the rounded upper weight at center i in trillionths.
Use the left endpoint and add one rounding unit. The checked lower bound prevents clipping. -/
def centerUpperWeight (i : ℕ) : ℕ :=
  Nat.add (Nat.div (2 * 10 ^ 21) (Nat.sub (centerInteger i) 1000)) 1

/-- Return twice the upper endpoint of box i in billionths.
This is the numerator of the curvature bound used for interpolation. -/
def centerCurveWeight (i : ℕ) : ℕ :=
  Nat.mul 2 (Nat.add (centerInteger i) 1000)

/-- The recurrence starting at b agrees with the corresponding range sum
by adjoining its last term. -/
private theorem partial_sum_eq (f : ℕ → ℕ) (b k : ℕ) :
    centerPartial f b k = ∑ i ∈ Finset.range k, f (b + i) := by
  induction k with
  | zero => rw [centerPartial, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [centerPartial, ih, Finset.sum_range_succ]
    rfl

/-- The first q full groups sum exactly the terms before index 100q.
Split the range at the beginning of the last group in the induction step. -/
private theorem block_sum_eq (f : ℕ → ℕ) (q : ℕ) :
    centerPartial (fun j => centerPartial f (Nat.mul 100 j) 100) 0 q =
      ∑ i ∈ Finset.range (100 * q), f i := by
  induction q with
  | zero => rw [centerPartial, Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ q ih =>
    rw [centerPartial, ih, Nat.mul_succ, Finset.sum_range_add]
    change _ + centerPartial f (100 * (0 + q)) 100 = _
    rw [Nat.zero_add, partial_sum_eq]

/-- For every n, grouping and then adding the final short group preserves
the range sum. The quotient and remainder by 100 recover its length. -/
private theorem center_sum_eq (f : ℕ → ℕ) (n : ℕ) : centerSum f n = ∑ i ∈ Finset.range n, f i := by
  unfold centerSum
  dsimp only
  rw [block_sum_eq, partial_sum_eq]
  change
    (∑ i ∈ Finset.range (100 * (n / 100)), f i) +
        (∑ i ∈ Finset.range (n % 100), f (100 * (n / 100) + i)) =
      _
  rw [← Finset.sum_range_add, Nat.div_add_mod]

/-- For a denominator k in billionths, the integer quotient gives the original
weight rounded down to trillionths. Move both scales under the floor before division. -/
private theorem floor_ratio (k : ℕ) :
    phaseFloor (2 / ((k : ℚ) / 10 ^ 9)) = ↑(2 * 10 ^ 21 / k : ℕ) / (10 ^ 12 : ℚ) := by
  have he : (2 / ((k : ℚ) / 10 ^ 9)) * 10 ^ 12 = ↑(2 * 10 ^ 21 : ℕ) / (k : ℚ) := by
    rw [div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    ring
  rw [phaseFloor, he, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv,
    Int.cast_natCast]

/-- Adding the radius to center i adds exactly 1000 to its numerator.
Keep the common denominator for the weight and curvature sums. -/
private theorem right_end (i : ℕ) :
    optimalCenter i + 1 / 1000000 = ↑(centerInteger i + 1000) / (10 ^ 9 : ℚ) := by
  rw [optimalCenter, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Below index 5500 the checked lower bound allows natural subtraction of 1000.
The resulting rational number is the left endpoint of box i. -/
private theorem left_end {i : ℕ} (hi : i < 5500) :
    optimalCenter i - 1 / 1000000 = ↑(centerInteger i - 1000 : ℕ) / (10 ^ 9 : ℚ) := by
  have h := (by decide : 1000 ≤ 14 * 10 ^ 9).trans (center_integer_lower hi)
  rw [optimalCenter, Nat.cast_sub h, Nat.cast_ofNat]
  ring

/-- The sum of n integer numerators divided by d is the rational sum with
common denominator d. Convert the finite index type to a range before grouping. -/
private theorem scaled_sum (f : ℕ → ℕ) (n : ℕ) (d : ℚ) :
    (∑ i : Fin n, (f i.val : ℚ) / d) = (centerSum f n : ℚ) / d := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (f i : ℚ) / d) n, center_sum_eq, Nat.cast_sum,
    Finset.sum_div]

/-- For any prefix length n the lower mass equals the sum of the integer
lower weights divided by 10^12. Rewrite each rounded reciprocal at its right endpoint. -/
theorem center_lower_mass_eq (n : ℕ) :
    (∑ i : Fin n, phaseFloor (2 / (optimalCenter i.val + 1 / 1000000))) =
      (centerSum centerLowerWeight n : ℚ) / 10 ^ 12 := by
  rw [← scaled_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [right_end, floor_ratio]
  rfl

/-- For a prefix of n centers the curvature sum has denominator 10^9.
Apply the right endpoint formula to each term before scaling the sum. -/
theorem center_curve_eq (n : ℕ) :
    (∑ i : Fin n, 2 * (optimalCenter i.val + 1 / 1000000)) =
      (centerSum centerCurveWeight n : ℚ) / 10 ^ 9 := by
  rw [← scaled_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [right_end, ← mul_div_assoc]
  change _ = (↑(2 * (centerInteger i.val + 1000) : ℕ) : ℚ) / 10 ^ 9
  rw [Nat.cast_mul, Nat.cast_ofNat]

/-- At all 5500 centers the rounded upper mass equals the sum of the integer
upper weights divided by 10^12, including the one-unit correction for each center. -/
theorem center_upper_mass_eq :
    (∑ i : Fin 5500, (phaseFloor (2 / (optimalCenter i.val - 1 / 1000000)) + 1 / 10 ^ 12)) =
      (centerSum centerUpperWeight 5500 : ℚ) / 10 ^ 12 := by
  rw [← scaled_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [left_end i.isLt, floor_ratio, ← add_div]
  change _ = (↑(2 * 10 ^ 21 / (centerInteger i.val - 1000) + 1 : ℕ) : ℚ) / 10 ^ 12
  rw [Nat.cast_add, Nat.cast_one]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
