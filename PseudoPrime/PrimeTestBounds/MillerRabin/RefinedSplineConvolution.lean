/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bernstein form of the refined spline convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The coefficient is zero after the padded integer convolution ends. -/
private theorem refined_padded_coeff_zero {k : ℕ} (hk : 578560 ≤ k) :
    refinedPaddedCoeff k = 0 := by
  have h₁ : ¬k < 3 := not_lt_of_ge ((by decide : 3 ≤ 578560).trans hk)
  have h₂ : min (k - 3) 289278 < k - 3 - 289278 :=
    (min_le_right _ _).trans_lt (Nat.lt_sub_iff_add_lt.mpr
      ((by decide : 289278 + 289278 < 578557).trans_le (Nat.le_sub_of_add_le hk)))
  rw [refinedPaddedCoeff, ite_eq_right h₁, refinedSplineConvCoeff,
    Finset.Icc_eq_empty_of_lt h₂, Finset.sum_empty]

/-- Insert the leading zero coefficients, then add two trailing zeros so
the closed-cell formula uses four entries even in the last cell. -/
private theorem refined_spline_padded_sum (x : ℝ) :
    (∑ k ∈ Finset.range 578559,
      (if k = 0 then 0 else (refinedSplineConvCoeff (k - 1) : ℝ)) *
        splineGridCubic (x - (k + 1 : ℕ))) =
      ∑ k ∈ Finset.range 578563, (refinedPaddedCoeff k : ℝ) * splineGridCubic (x + 1 - k) := by
  let g (k : ℕ) : ℝ := (refinedPaddedCoeff k : ℝ) * splineGridCubic (x + 1 - k)
  change _ = ∑ k ∈ Finset.range 578563, g k
  have h₀ : g 0 = 0 := by simp only [g, refinedPaddedCoeff, ite_eq_left (by decide : 0 < 3),
    Int.cast_zero, zero_mul]
  have h₁ : g 1 = 0 := by simp only [g, refinedPaddedCoeff, ite_eq_left (by decide : 1 < 3),
    Int.cast_zero, zero_mul]
  have hz {k : ℕ} (hk : 578560 ≤ k) : g k = 0 := by
    simp only [g, refined_padded_coeff_zero hk, Int.cast_zero, zero_mul]
  rw [show 578563 = 578562 + 1 by rfl, Finset.sum_range_succ g 578562,
    hz (by decide : 578560 ≤ 578562), add_zero]
  rw [show 578562 = 578561 + 1 by rfl, Finset.sum_range_succ g 578561,
    hz (by decide : 578560 ≤ 578561), add_zero]
  rw [show 578561 = 578560 + 1 by rfl, Finset.sum_range_succ' g 578560, h₀, add_zero]
  rw [show 578560 = 578559 + 1 by rfl, Finset.sum_range_succ' (fun k ↦ g (k + 1)) 578559,
    h₁, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hk : k + 1 + 1 < 3 ↔ k = 0 := by
    rw [Nat.add_assoc]
    exact (Nat.add_lt_add_iff_right (k := 2)).trans Nat.lt_one_iff
  have hsub : k + 1 + 1 - 3 = k - 1 := by
    rw [Nat.add_assoc]
    exact Nat.add_sub_add_right k 2 1
  have harg : x - (k + 1 : ℕ) = x + 1 - (k + 1 + 1 : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  simp only [g, refinedPaddedCoeff, hk, hsub, Int.cast_ite, Int.cast_zero, harg]

/-- Only four integer translates of the compact cubic contribute on a
closed unit cell. The endpoints of the cubic support contribute zero. -/
private theorem refined_cell_sum {j : ℕ} (hj : j < 578560) {s : ℝ}
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (∑ k ∈ Finset.range 578563,
      (refinedPaddedCoeff k : ℝ) * splineGridCubic ((j : ℝ) + s + 1 - k)) =
      ∑ k ∈ Finset.Icc j (j + 3),
        (refinedPaddedCoeff k : ℝ) * splineGridCubic ((j : ℝ) + s + 1 - k) := by
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hk).2.trans_lt (Nat.add_lt_add_right hj 3))
  · intro k _ hk
    rw [spline_grid_cubic_zero, mul_zero]
    rcases lt_or_ge k j with h | h
    · right
      have hc : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [hc, h₀]
    · left
      have h' : j + 3 < k := lt_of_not_ge (fun h' ↦ hk (Finset.mem_Icc.mpr ⟨h, h'⟩))
      have hc : (j : ℝ) + 4 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h'
      linarith only [hc, h₁]

/-- In every closed cell of the convolution grid, the refined spline
convolution is the Bernstein cubic with the four certified integer
controls. The denominator accounts for the cubic, grid, and height scales. -/
theorem integral_refined_spline_cell {j : ℕ} (hj : j < 578560) {s : ℝ}
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    let u := ((j : ℝ) + s) / 10240 - 13 / 2
    let (a, b, c, d) := refinedSplineControls j
    (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) =
      cubicBernstein a b c d s / (6 * 10240 * (10 ^ 15) ^ 2) := by
  dsimp only
  rw [integral_refined_spline_coeff, refined_spline_padded_sum]
  rw [show 10240 * (((j : ℝ) + s) / 10240 - 13 / 2 + 13 / 2) = j + s by ring]
  rw [refined_cell_sum hj h₀ h₁]
  let f (k : ℕ) : ℝ := (refinedPaddedCoeff k : ℝ) * splineGridCubic ((j : ℝ) + s + 1 - k)
  change (∑ k ∈ Finset.Icc j (j + 3), f k) / _ = _
  rw [show j + 3 = j + 2 + 1 from (Nat.add_assoc j 2 1).symm,
    Finset.sum_Icc_succ_top (show j ≤ j + 2 + 1 from (Nat.le_add_right j 2).trans (Nat.le_succ _)),
    show j + 2 = j + 1 + 1 from (Nat.add_assoc j 1 1).symm,
    Finset.sum_Icc_succ_top (show j ≤ j + 1 + 1 from (Nat.le_succ j).trans (Nat.le_succ _)),
    Finset.sum_Icc_succ_top (Nat.le_succ j),
    Finset.Icc_self, Finset.sum_singleton]
  have ha (n : ℕ) : (j : ℝ) + s + 1 - (j + n : ℕ) = s + 1 - n := by
    simp only [Nat.cast_add]
    ring
  obtain ⟨e₁, h⟩ := Prod.mk.inj (spline_grid_cubic_cell h₀ h₁)
  obtain ⟨e₂, h⟩ := Prod.mk.inj h
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj h
  rw [Nat.add_assoc j 1 1, Nat.add_assoc j 2 1]
  simp only [f, ha, Nat.cast_one, add_sub_cancel_right,
    show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num only,
    show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num only,
    show (j : ℝ) + s + 1 - j = s + 1 by ring,
    show s + 1 - 2 = s - 1 by ring, show s + 1 - 3 = s - 2 by ring,
    e₁, e₂, e₃, e₄, refinedSplineControls, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    cubicBernstein]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
