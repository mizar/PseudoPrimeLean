/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ReciprocalEndpointBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt

/-! # Two-endpoint estimates for reciprocal Mangoldt smoothing -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For a positive real cutoff in `[m,m+1]`, the reciprocal Mangoldt sum
equals its fixed sum over indices through `m`. At the right endpoint
the extra summand has zero weight. -/
private theorem reciprocalMangoldt_fixed_cell {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) (hx₀ : 0 < x) :
    reciprocalWeightedMangoldtSum x = ∑ n ∈ Finset.Ioc 0 m, reciprocalWeightedMangoldtTerm x n := by
  rw [reciprocalWeightedMangoldtSum]
  rcases eq_or_lt_of_le hx.2 with h | h
  · have hfloor : ⌊x⌋₊ = m + 1 := by rw [h, ← Nat.cast_succ, Nat.floor_natCast]
    rw [hfloor, Finset.sum_Ioc_succ_top (Nat.zero_le m), reciprocalWeightedMangoldtTerm, h]
    simp only [Nat.cast_succ, div_self (h ▸ hx₀.ne'), sub_self, mul_zero, add_zero]
  · rw [(Nat.floor_eq_iff hx₀.le).2 ⟨hx.1, h⟩]

/-- On the closed cell `[m,m+1]`, the reciprocal Mangoldt sum is a
constant minus the fixed Chebyshev sum divided by the cutoff. Expand the
individual weights and split the finite sum. -/
private theorem reciprocalMangoldt_cell_eq {m : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1))
    (hx₀ : 0 < x) :
    reciprocalWeightedMangoldtSum x =
      (∑ n ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
        (∑ n ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt n) * x⁻¹ := by
  rw [reciprocalMangoldt_fixed_cell hx hx₀, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  rw [reciprocalWeightedMangoldtTerm]
  rw [mul_sub, mul_one, ← mul_div_assoc, div_mul_cancel₀ _ hn₀, div_eq_mul_inv _ x]

/-- After subtracting a nonnegative multiple of `log x` and a constant
from the reciprocal Mangoldt sum, its two endpoint values on a positive
integer cell enclose the interior up to the upper loss `α/(8m²)`. -/
theorem reciprocalMangoldt_endpoint_bounds {m : ℕ} (hm : 0 < m) {α K x : ℝ} (hα : 0 ≤ α)
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1)) :
    let R := fun y : ℝ ↦ reciprocalWeightedMangoldtSum y - α * Real.log y - K
    min (R m) (R ((m : ℝ) + 1)) ≤ R x ∧
      R x ≤ max (R m) (R ((m : ℝ) + 1)) + α / (8 * (m : ℝ) ^ 2) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (m : ℝ) ≤ (m : ℝ) + 1 := (lt_add_one _).le
  have h :=
    Analysis.reciprocal_log_endpoint_bounds (C :=
      (∑ n ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt n / (n : ℝ)) - K) (A :=
      ∑ n ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt n) hm₀ hα hx
  dsimp only at h ⊢
  rw [reciprocalMangoldt_cell_eq (Set.left_mem_Icc.mpr hm₁) hm₀,
    reciprocalMangoldt_cell_eq (Set.right_mem_Icc.mpr hm₁) (hm₀.trans_le hm₁),
    reciprocalMangoldt_cell_eq hx (hm₀.trans_le hx.1)]
  simpa only [sub_right_comm] using h

end PseudoPrime.AnalyticNumberTheory.Arithmetic
