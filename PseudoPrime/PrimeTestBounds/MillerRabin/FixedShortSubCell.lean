/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortDirectMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation

/-! # Direct prime-power weights on the mesh of step 1/3200 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow

/-- Integer numerator at subdivision t of lag j. The allowed range
includes t = 32, which is the first node of the next coarse interval. -/
def subLag (a : ShortRow) (j t : ℕ) : ℤ :=
  (32 - (t : ℤ)) * a.lag j + (t : ℤ) * a.lag (j + 1)

/-- The normalized test value at a fine subdivision. The common denominator
32 W is the unit used for all integer direct comparisons. -/
noncomputable def subNode (a : ShortRow) (j t : ℕ) : ℝ :=
  (a.subLag j t : ℝ) / (32 * a.W)

variable {a : ShortRow}

/-- A signed normalized lag has magnitude at most one. Apply the usual
energy bound to absolute heights after the finite triangle inequality. -/
theorem Valid.node_abs (ha : a.Valid) (j : ℕ) : |a.node j| ≤ 1 := by
  have hb := grid_lag_le_square_mass (a.s * a.n) j (fun i ↦ |a.fine i|)
  simp only [sq_abs, ← abs_mul] at hb
  rw [node, ← ha.knot, gridLag, abs_div, abs_of_pos ha.mass_pos, div_le_iff₀ ha.mass_pos, one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans hb

/-- Splitting a lag interval into 32 equal parts gives the linear
interpolation formula even at a shared endpoint. -/
theorem sub_node_eq (a : ShortRow) (j t : ℕ) :
    a.subNode j t = ((32 - (t : ℝ)) * a.node j + t * a.node (j + 1)) / 32 := by
  simp only [subNode, subLag, node, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast]
  ring

/-- Convex interpolation preserves the bound on the absolute value.
This uniform estimate makes rounding errors independent of the row. -/
theorem Valid.sub_node_abs (ha : a.Valid) (j : ℕ) {t : ℕ} (ht : t ≤ 32) : |a.subNode j t| ≤ 1 := by
  have h : (t : ℝ) ≤ 32 := by exact_mod_cast ht
  rw [sub_node_eq, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 32),
    div_le_iff₀ (by norm_num only : (0 : ℝ) < 32)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
  exact
    (add_le_add (mul_le_mul_of_nonneg_left (ha.node_abs j) (sub_nonneg.mpr h))
          (mul_le_mul_of_nonneg_left (ha.node_abs (j + 1)) (Nat.cast_nonneg t))).trans_eq
      (by ring)

/-- If 3200 x lies in [i,i+1], the two fine endpoint values suffice
to evaluate the test. The last subdivision stays in its closed coarse cell. -/
theorem test_sub_cell {i : ℕ} {x : ℝ} (hi : i / 32 < a.s * a.n) (hl : (i : ℝ) ≤ 3200 * x)
    (hu : 3200 * x ≤ i + 1) :
    a.test x =
      (1 - (3200 * x - i)) * a.subNode (i / 32) (i % 32) +
        (3200 * x - i) * a.subNode (i / 32) (i % 32 + 1) := by
  have he : 32 * (↑(i / 32) : ℝ) + ↑(i % 32) = i := by exact_mod_cast Nat.div_add_mod i 32
  have ht : (↑(i % 32) : ℝ) + 1 ≤ 32 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt i (by decide : 0 < 32))
  have h₀ : (1 / 100 : ℝ) * ↑(i / 32) ≤ x := by
    linarith only [he, hl, Nat.cast_nonneg (α := ℝ) (i % 32)]
  have h₁ : x ≤ (1 / 100 : ℝ) * (↑(i / 32) + 1) := by linarith only [he, hu, ht]
  have h :=
    cellSpline_line (by norm_num only : (0 : ℝ) < 1 / 100) hi h₀ h₁ a.node
      (show x ∈ Set.Icc x x from ⟨le_rfl, le_rfl⟩)
  rw [test, h, sub_node_eq, sub_node_eq, Nat.cast_succ]
  linear_combination -((a.node (i / 32 + 1) - a.node (i / 32)) / 32) * he

end PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow
