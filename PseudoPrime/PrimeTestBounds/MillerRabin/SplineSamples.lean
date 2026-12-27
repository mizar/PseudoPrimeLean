/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! # Integer samples of the fixed Miller–Rabin spline staircase -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The unit-width overlap of two translated grid cells is a triangular hat.
This form extends the overlap by zero off the two-cell support. -/
@[expose]
def splineGridHat (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

/-- Within a cell of the normalized grid, only the hats at the two endpoints
contribute. The finite sum is exactly linear interpolation of those values. -/
theorem spline_grid_interpolate (s : Finset ℕ) (c : ℕ → ℝ) {k : ℕ} {t : ℝ} (hk : k ∈ s)
    (hk' : k + 1 ∈ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ j ∈ s, c j * splineGridHat ((k : ℝ) + t - j)) = (1 - t) * c k + t * c (k + 1) := by
  have hsub : {k, k + 1} ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨hk, Finset.singleton_subset_iff.mpr hk'⟩
  have hz : ∀ j ∈ s, j ∉ ({k, k + 1} : Finset ℕ) → c j * splineGridHat ((k : ℝ) + t - j) = 0 := by
    intro j _ hj
    have hne : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self _ _)
    have hne' : j ≠ k + 1 := fun h ↦ hj (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have habs : 1 ≤ |(k : ℝ) + t - j| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hc : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact (by linarith only [hc, ht₀] : 1 ≤ (k : ℝ) + t - j).trans (le_abs_self _)
      · have hj' : k + 1 < j := lt_of_le_of_ne (Nat.succ_le_of_lt h) hne'.symm
        have hc : (k : ℝ) + 2 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj')
        exact (by linarith only [hc, ht₁] : 1 ≤ -((k : ℝ) + t - j)).trans (neg_le_abs _)
    rw [splineGridHat, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  rw [← Finset.sum_subset hsub hz,
    Finset.sum_insert
      (by exact fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (Finset.mem_singleton.mp h)),
    Finset.sum_singleton, splineGridHat, splineGridHat]
  rw [show (k : ℝ) + t - (k : ℝ) = t by ring, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + t - ((k : ℝ) + 1) = t - 1 by ring, abs_of_nonneg ht₀,
    abs_of_nonpos (sub_nonpos.mpr ht₁), max_eq_right (sub_nonneg.mpr ht₁)]
  rw [show 1 - -(t - 1) = t by ring, max_eq_right ht₀, mul_comm (c k), mul_comm (c (k + 1))]

end PseudoPrime.PrimeTestBounds.MillerRabin
