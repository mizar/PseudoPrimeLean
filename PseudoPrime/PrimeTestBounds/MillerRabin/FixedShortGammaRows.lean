/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaTable

/-! # Integer enclosures and constant suffixes in the shared gamma table -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A row encloses the ratio at j between a/S and b/S. The initial
bounds and each outward rounding through index t are checked by cross
multiplication. A zero lower bound at t permits a constant suffix. -/
structure GammaGridRow (j S t a b : ℕ) (l u : ℕ → ℕ) : Prop where
  scale : 0 < S
  cap : b ≤ S
  ratio : Real.exp (-(4 * (j : ℝ) + 1) / 200) * S ∈ Set.Icc (a : ℝ) (b : ℝ)
  lower : l 0 * (4 * j + 1) ^ 2 + 800 * b ≤ 800 * S
  upper : 800 * S ≤ u 0 * (4 * j + 1) ^ 2 + 800 * a
  down : ∀ k < t, l (k + 1) * S ≤ l k * a
  up : ∀ k < t, u k * b ≤ u (k + 1) * S
  stop : l t = 0

variable {j S t a b : ℕ} {l u : ℕ → ℕ}

private theorem GammaGridRow.start (h : GammaGridRow j S t a b l u) :
    gammaGridCoeff j 0 * S ∈ Set.Icc (l 0 : ℝ) (u 0 : ℝ) := by
  have hl : (l 0 : ℝ) * (4 * (j : ℝ) + 1) ^ 2 + 800 * b ≤ 800 * S := by exact_mod_cast h.lower
  have hu : 800 * (S : ℝ) ≤ (u 0 : ℝ) * (4 * (j : ℝ) + 1) ^ 2 + 800 * a := by exact_mod_cast h.upper
  have hp := sq_pos_of_pos (show 0 < 4 * (j : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) j])
  simp only [gammaGridCoeff, pow_zero, mul_one, div_mul_eq_mul_div, Set.mem_Icc, le_div_iff₀ hp,
    div_le_iff₀ hp]
  constructor
  · linarith only [hl, h.ratio.2]
  · linarith only [hu, h.ratio.1]

/-- For any requested lag, read the row only up to its stop index.
After that index the old interval contains its product with any ratio
in [0,1], so even an early stop is sound once the lower endpoint is zero. -/
theorem GammaGridRow.bound (h : GammaGridRow j S t a b l u) (k : ℕ) :
    gammaGridCoeff j k * S ∈ Set.Icc (l (min k t) : ℝ) (u (min k t) : ℝ) := by
  induction k with
  | zero => simpa only [Nat.zero_min] using h.start
  | succ k ih =>
    let q := Real.exp (-(4 * (j : ℝ) + 1) / 200)
    have hp : (0 : ℝ) < S := Nat.cast_pos.mpr h.scale
    have hq : 0 ≤ q := Real.exp_nonneg _
    have hv : 0 ≤ gammaGridCoeff j k * S := (Nat.cast_nonneg _).trans ih.1
    have he : gammaGridCoeff j (k + 1) * S = gammaGridCoeff j k * S * q := by
      simp only [gammaGridCoeff, q, pow_succ]
      ring
    rw [he]
    by_cases hk : k < t
    · rw [min_eq_left hk.le] at ih
      rw [min_eq_left hk]
      have hl : (l (k + 1) : ℝ) * S ≤ (l k : ℝ) * a := by exact_mod_cast h.down k hk
      have hu : (u k : ℝ) * b ≤ (u (k + 1) : ℝ) * S := by exact_mod_cast h.up k hk
      constructor
      · apply le_of_mul_le_mul_right _ hp
        rw [mul_assoc (gammaGridCoeff j k * S)]
        exact hl.trans (mul_le_mul ih.1 h.ratio.1 (Nat.cast_nonneg _) hv)
      · apply le_of_mul_le_mul_right _ hp
        rw [mul_assoc (gammaGridCoeff j k * S)]
        exact (mul_le_mul ih.2 h.ratio.2 (mul_nonneg hq hp.le) (Nat.cast_nonneg _)).trans hu
    · have ht := le_of_not_gt hk
      rw [min_eq_right ht] at ih
      rw [min_eq_right (ht.trans (Nat.le_succ k)), h.stop, Nat.cast_zero]
      have hq' : q ≤ 1 :=
        le_of_mul_le_mul_right
          (h.ratio.2.trans
            (by
              rw [one_mul]; exact Nat.cast_le.mpr h.cap))
          hp
      exact ⟨mul_nonneg hv hq, (mul_le_of_le_one_right hv hq').trans ih.2⟩

/-- Add the integer enclosures column by column and divide only once.
The resulting two columns apply to every grid length up to M. -/
theorem gammaGridBounds_of_rows {J S : ℕ} (hS : 0 < S) (M : ℕ) (t a b : ℕ → ℕ) (l u : ℕ → ℕ → ℕ)
    (hr : ∀ j < J, GammaGridRow j S (t j) (a j) (b j) (l j) (u j)) :
    GammaGridBounds J M (fun k ↦ (↑(∑ j ∈ Finset.range J, l j (min k (t j))) : ℝ) / S)
      (fun k ↦ (↑(∑ j ∈ Finset.range J, u j (min k (t j))) : ℝ) / S) := by
  intro k _
  have hp : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  simp only [Set.mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp, Nat.cast_sum, Finset.sum_mul]
  exact
    ⟨Finset.sum_le_sum fun j hj ↦ ((hr j (Finset.mem_range.mp hj)).bound k).1,
      Finset.sum_le_sum fun j hj ↦ ((hr j (Finset.mem_range.mp hj)).bound k).2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
