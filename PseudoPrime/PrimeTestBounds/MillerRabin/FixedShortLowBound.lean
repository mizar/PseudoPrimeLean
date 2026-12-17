/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowMass

/-! # Low row comparisons from a signed tail minorant -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow

/-- The row has enough mass after the gamma charge at multiplier r
to exceed the level bound D. The tail minorant and its lower estimate
may come from either the direct psi bound or the integrated estimate. -/
def LowBound (a : ShortRow) (r m : ℕ) (D : ℝ) : Prop :=
  a.Valid ∧
    a.s * a.n = 1600 ∧
    1 ≤ r ∧
    ∃ (v : ℝ → ℝ) (T : ℝ),
      (∀ t ∈ Set.Ioc 12.1 16, v t ≤ min (r * a.test t) (-a.test t)) ∧
        T ≤ logCellMass v 12.1 16 ∧
        D + r * ((a.G : ℝ) / a.W) < (directScore a r m : ℝ) / (32 * a.W * 10 ^ 20) + T

variable {a : ShortRow} {r m : ℕ} {D U : ℝ}

/-- Transfer the low bound to the full trace sum of the normalized
autocorrelation, replacing the integer gamma estimate by its true value. -/
theorem LowBound.test (h : a.LowBound r m D) :
    ∃ (f : ℝ → ℝ) (N : ℕ), ShortTest f N ∧ D + r * compactEvenGamma f < traceMass r m f N := by
  obtain ⟨ha, hl, hr, v, T, hv, ht, hm⟩ := h
  refine ⟨_, _, ha.low_test hl, ?_⟩
  have hg : compactEvenGamma (gridCorrelation (a.s * a.n) (1 / 100) a.fine) ≤ (a.G : ℝ) / a.W :=
    (le_div_iff₀ (Nat.cast_pos.mpr ha.positive : (0 : ℝ) < a.W)).mpr
      (by
        rw [mul_comm]; exact ha.gamma)
  exact
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg r)) _)
      (hm.trans_le (ha.low_mass hl hr hv ht))

/-- Multiplier one supplies the single-character test at either index
threshold b. Its level budget includes the factor b in the square bound. -/
theorem LowBound.single {b : ℕ} (h : a.LowBound 1 m ((U + Real.log b) / 2)) :
    SingleMassAbove b U m := by
  obtain ⟨f, N, hf, ht⟩ := h.test
  exact ⟨f, N, hf, by simpa only [Nat.cast_one, one_mul] using ht⟩

/-- The same certificate gives the nonprincipal quotient comparison
with multiplier r and log conductor budget two thirds of U. -/
theorem LowBound.family (h : a.LowBound r m ((r : ℝ) * (2 * U / 3))) : FamilyMassAbove r U m := by
  obtain ⟨f, N, hf, ht⟩ := h.test
  exact
    ⟨f, N, hf, by
      rw [mul_add]; exact ht⟩

/-- For multiplier three the same mass controls the three quadratic
pair characters. This is the ordinary uniform comparison. -/
theorem LowBound.triple (h : a.LowBound 3 m (2 * U)) : SignedMassAbove U m := by
  obtain ⟨f, N, ⟨he, hc, hs, h0, ht, R, K, hr, hk, hf, hp⟩, hm⟩ := h.test
  rw [Nat.cast_ofNat, trace_mass_three] at hm
  exact ⟨f, R, K, N, he, hc, hs, h0, hr, ht, hk, hf, hp, hm⟩

end PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow
