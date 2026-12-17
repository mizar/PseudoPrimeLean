/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCoarseMesh
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortInitial

/-! # Computing signed mesh minima on intervals of constant sign -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem free_block (a : ShortRow) (r k : ℕ) (v c : ℤ)
    (h : ∀ j : ℕ, j < 32 → a.meshFree r (32 * k + j) = c * a.meshLag (32 * k + j)) :
    readMesh (a.meshFree r) 5 (32 * k) v = c * readMesh a.meshLag 5 (32 * k) v := by
  rw [read_mesh_eq, read_mesh_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split
  · rw [h j (Finset.mem_range.mp hj)]
    ring
  · rw [mul_zero]

private theorem mesh_interp (a : ShortRow) (k j : ℕ) (h : j < 32) :
    a.meshLag (32 * k + j) = (32 - (j : ℤ)) * a.lag k + (j : ℤ) * a.lag (k + 1) := by
  rw [ShortRow.meshLag, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h, ShortRow.subLag]

private theorem free_nonneg (a : ShortRow) (r k : ℕ) (v : ℤ) (h : 0 ≤ a.lag k ∧ 0 ≤ a.lag (k + 1)) :
    readMesh (a.meshFree r) 5 (32 * k) v = (-1) * readMesh a.meshLag 5 (32 * k) v := by
  apply free_block
  intro j hj
  have h32 : (j : ℤ) ≤ 32 := by exact_mod_cast hj.le
  have hz : 0 ≤ a.meshLag (32 * k + j) := by
    rw [mesh_interp a k j hj]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h32) h.1) (mul_nonneg (Int.natCast_nonneg j) h.2)
  rw [ShortRow.meshFree, neg_one_mul]
  exact min_eq_right (le_trans (neg_nonpos.mpr hz) (mul_nonneg (Int.natCast_nonneg r) hz))

private theorem free_nonpos (a : ShortRow) (r k : ℕ) (v : ℤ) (h : a.lag k ≤ 0 ∧ a.lag (k + 1) ≤ 0) :
    readMesh (a.meshFree r) 5 (32 * k) v = (r : ℤ) * readMesh a.meshLag 5 (32 * k) v := by
  apply free_block
  intro j hj
  have h32 : (j : ℤ) ≤ 32 := by exact_mod_cast hj.le
  have hz : a.meshLag (32 * k + j) ≤ 0 := by
    rw [mesh_interp a k j hj]
    exact
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h32) h.1)
        (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j) h.2)
  rw [ShortRow.meshFree]
  exact
    min_eq_left
      (le_trans (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) hz) (neg_nonneg.mpr hz))

/-- Compute the minimum on one block. Equal endpoint signs allow a
single linear dot product. A sign change requires the original fine mesh. -/
def freeLeaf (a : ShortRow) (r k : ℕ) (v x y : ℤ) : ℤ :=
  if 0 ≤ a.lag k ∧ 0 ≤ a.lag (k + 1) then (-1) * coarseDot a 0 k x y
  else
    if a.lag k ≤ 0 ∧ a.lag (k + 1) ≤ 0 then (r : ℤ) * coarseDot a 0 k x y
    else readMesh (a.meshFree r) 5 (32 * k) v

/-- Recursively evaluate free signs using the checked projected weights
and the fine digits for the blocks that cross zero. -/
def coarseFree (a : ShortRow) (r : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, k, v, x, y => freeLeaf a r k v x y
  | d + 1, k, v, x, y =>
    if v = 0 then 0
    else
      let b := (2 ^ 96 : ℤ) ^ (2 ^ d : ℕ)
      let c := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
      coarseFree a r d k (v % c) (x % b) (y % b) +
        coarseFree a r d (k + 2 ^ d) (v / c) (x / b) (y / b)

/-- A successful projection check also preserves the minimum with
multiplier r, by applying the fixed-sign identities at each leaf. -/
theorem coarse_free_sound (a : ShortRow) (r d k : ℕ) (v x y : ℤ)
    (h : coarseMeshCheck d k v x y = true) :
    readMesh (a.meshFree r) (d + 5) (32 * k) v = coarseFree a r d k v x y := by
  induction d generalizing k v x y with
  | zero =>
    have he : readMesh a.meshLag 5 (32 * k) v = coarseDot a 0 k x y :=
      coarse_check_sound a 0 k v x y h
    rw [coarseFree, freeLeaf, ← he]
    split
    · next hp => exact free_nonneg a r k v hp
    · split
      · next hn => exact free_nonpos a r k v hn
      · rfl
  | succ d ih =>
    rw [coarseMeshCheck] at h
    rw [show d.succ + 5 = (d + 5).succ by rfl, readMesh, coarseFree]
    split at h
    · rw [decide_eq_true_eq] at h
      rw [ite_eq_left h.1, ite_eq_left h.1]
    · next hne =>
        rw [Bool.and_eq_true] at h
        have he : 32 * k + 2 ^ (d + 5) = 32 * (k + 2 ^ d) := by
          rw [pow_add, Nat.left_distrib, Nat.mul_comm 32 (2 ^ d)]
          rfl
        rw [ite_eq_right (not_or.mp hne).1, ite_eq_right (not_or.mp hne).1, he]
        exact congrArg₂ (· + ·) (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)

end PseudoPrime.PrimeTestBounds.MillerRabin
