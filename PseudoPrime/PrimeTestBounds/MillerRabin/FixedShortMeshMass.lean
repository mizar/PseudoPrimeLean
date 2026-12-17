/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortInitial

/-! # Direct mass lower bounds for either comparison multiplier -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a positive integer multiplier and a natural cutoff, the integer
score divided by its scale bounds the exact direct mass below. The error
comes only from splitting and rounding, including near a change of sign. -/
theorem ShortRow.Valid.score_le_mass {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (directScore a r m : ℝ) / (32 * a.W * 10 ^ 20) ≤ directMass r m a.test := by
  have hw : (0 : ℝ) < 32 * a.W :=
    mul_pos (by norm_num only) (Nat.cast_pos.mpr ha.positive)
  have h := direct_split_le direct_record_valid ha hn
    (show (1 : ℝ) ≤ r by exact_mod_cast hr) m
  rw [div_le_iff₀ (mul_pos hw (by norm_num only : (0 : ℝ) < 10 ^ 20)),
    mul_comm (directMass _ _ _), mul_assoc]
  simp only [directScore, direct_pairs_cast, ha.score_eq, direct_pairs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h) hw.le

/-- Combine a certified mesh dot product and a covered-base gain into the
scaled lower bound, using the total rounding allowance for this multiplier. -/
theorem ShortRow.Valid.mass_of_mesh {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {r m : ℕ} (hr : 1 ≤ r)
    {F G : ℤ} (hf : meshDot (a.meshFree r) = F) (hg : directGain a 0 m = G) :
    ((F - ((r : ℤ) * (32 * a.W)) * 16394915082 + (r + 1 : ℤ) * G : ℤ) : ℝ) /
      (32 * a.W * 10 ^ 20) ≤ directMass r m a.test := by
  have h := ha.score_le_mass hn hr m
  rw [direct_score_mesh, hf, hg] at h
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
