/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshDot

/-! # Initial signed scores from shared mesh data -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer numerator of the signed test at fine mesh index i. The
denominator is 32 W, including at the last knot of a coarse interval. -/
def ShortRow.meshLag (a : ShortRow) (i : ℕ) : ℤ :=
  a.subLag (i / 32) (i % 32)

/-- The right endpoint of a record can be read at the next mesh index.
At residue 31 the two descriptions agree at the common coarse knot. -/
theorem ShortRow.mesh_next (a : ShortRow) (i : ℕ) :
    a.meshLag (i + 1) = a.subLag (i / 32) (i % 32 + 1) := by
  have h : i + 1 = 32 * (i / 32) + (i % 32 + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod]
  rw [meshLag, h, Nat.mul_add_div (by decide), Nat.mul_add_mod]
  rcases (Nat.succ_le_of_lt (Nat.mod_lt i (by decide : 0 < 32))).lt_or_eq with hl | he
  · rw [Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mod_eq_of_lt hl]
  · change i % 32 + 1 = 32 at he
    rw [he, Nat.div_self (by decide), Nat.mod_self]
    simp only [subLag, Nat.cast_ofNat, Nat.cast_zero, sub_zero, zero_mul, add_zero, sub_self,
      zero_add]

/-- Worst signed integer trace at an uncovered knot for multiplier r. -/
def ShortRow.meshFree (a : ShortRow) (r i : ℕ) : ℤ :=
  min ((r : ℤ) * a.meshLag i) (-a.meshLag i)

private theorem score_zero (a : ShortRow) (r : ℕ) (b : DirectSplit) {p : ℕ} (hp : 0 < p) :
    b.score a r 0 p + ((r : ℤ) * (32 * a.W)) * b.err = b.dot (a.meshFree r) := by
  simp only [DirectSplit.score, knotTrace, not_le.mpr hp, ite_false, DirectSplit.dot,
    ShortRow.meshFree, ShortRow.mesh_next]
  unfold ShortRow.meshLag
  ring

private theorem direct_zero_sum (a : ShortRow) (r : ℕ) :
    directScore a r 0 + ((r : ℤ) * (32 * a.W)) * 16394915082 = meshDot (a.meshFree r) := by
  rw [directScore, ← direct_error_total, ← direct_pairs_mul, ← direct_pairs_add, ← direct_mesh_dot]
  exact
    le_antisymm (direct_pairs_mono fun _ _ hp ↦ (score_zero a r _ hp.1.pos).le)
      (direct_pairs_mono fun _ _ hp ↦ (score_zero a r _ hp.1.pos).ge)

/-- The initial score at m uses the shared worst trace and the gain for
the covered bases. Subtract the certified allowance exactly once. -/
theorem direct_score_mesh (a : ShortRow) (r m : ℕ) :
    directScore a r m =
      meshDot (a.meshFree r) - ((r : ℤ) * (32 * a.W)) * 16394915082 +
        (r + 1 : ℤ) * directGain a 0 m := by
  rw [direct_score_step a r (Nat.zero_le m), ← direct_zero_sum, add_sub_cancel_right]

end PseudoPrime.PrimeTestBounds.MillerRabin
