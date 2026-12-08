/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.UniformGridCover
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Coverage by the leaves of a dyadic interval partition -/

public section

namespace PseudoPrime.Analysis

/-- A binary partition of a closed interval. Each split divides its
parent at the midpoint, so only the shape needs to be stored. -/
inductive DyadicPartition where
  | leaf
  | split (left right : DyadicPartition)

/-- The closed rational intervals in a dyadic partition, listed from
left to right. Both children of a split include the common midpoint. -/
def DyadicPartition.intervals : DyadicPartition → ℚ → ℚ → List (ℚ × ℚ)
  | .leaf, l, r => [(l, r)]
  | .split left right, l, r => left.intervals l ((l + r) / 2) ++ right.intervals ((l + r) / 2) r

/-- Every real point in the parent interval belongs to at least one leaf.
The proof does not inspect or numerically compare the stored tree shapes. -/
theorem DyadicPartition.covers (tree : DyadicPartition) {l r : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x)
    (hr : x ≤ (r : ℝ)) : ∃ p ∈ tree.intervals l r, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) := by
  induction tree generalizing l r with
  | leaf => exact ⟨(l, r), List.mem_cons_self, hl, hr⟩
  | split left right ihl ihr =>
    let mid := (l + r) / 2
    rcases le_or_gt x (mid : ℝ) with hx | hx
    · obtain ⟨p, hp, hpl, hpr⟩ := ihl hl hx
      exact ⟨p, List.mem_append_left _ hp, hpl, hpr⟩
    · obtain ⟨p, hp, hpl, hpr⟩ := ihr hx.le hr
      exact ⟨p, List.mem_append_right _ hp, hpl, hpr⟩

/-- A family of partitions of the unit intervals from zero through
`n` covers the whole closed interval. The conclusion uses the midpoint
and radius form expected by Taylor remainder bounds. -/
theorem dyadic_unit_cover {n : ℕ} (trees : Fin n → DyadicPartition) (hn : 0 < n) {x : ℝ}
    (hl : 0 ≤ x) (hr : x ≤ n) :
    ∃ (i : Fin n) (p : ℚ × ℚ),
      p ∈ (trees i).intervals i.val (i.val + 1) ∧
        |x - ((p.1 : ℝ) + (p.2 : ℝ)) / 2| ≤ ((p.2 : ℝ) - (p.1 : ℝ)) / 2 := by
  obtain ⟨i, hi, hj⟩ :=
    uniform_grid_cover 0 1 n hn x hl (by simpa only [mul_one, zero_add] using hr)
  simp only [mul_one, zero_add] at hi hj
  have hl' : ((i.val : ℚ) : ℝ) ≤ x := by simpa only [Rat.cast_natCast] using hi
  have hr' : x ≤ (((i.val : ℚ) + 1 : ℚ) : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hj
  obtain ⟨p, hp, hpl, hpr⟩ := (trees i).covers hl' hr'
  exact ⟨i, p, hp, abs_le.mpr ⟨by linarith only [hpl], by linarith only [hpr]⟩⟩

end PseudoPrime.Analysis
