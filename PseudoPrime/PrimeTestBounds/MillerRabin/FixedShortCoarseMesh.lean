/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCoveredMesh
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortReadMesh

/-! # Projecting the linear mesh onto the hundredth grid -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For one block of 32 knots the affine interpolation uses only the
two endpoint lags. The weighted coefficients are independent of the row. -/
theorem mesh_block (a : ShortRow) (k : ℕ) (v : ℤ) :
    readMesh a.meshLag 5 (32 * k) v =
      readMesh (fun i ↦ 32 - (i % 32 : ℕ)) 5 (32 * k) v * a.lag k +
        readMesh (fun i ↦ (i % 32 : ℕ)) 5 (32 * k) v * a.lag (k + 1) := by
  rw [read_mesh_eq, read_mesh_eq, read_mesh_eq, Finset.sum_mul, Finset.sum_mul, ←
    Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j < 32 := Finset.mem_range.mp hj
  split
  · rw [ShortRow.meshLag, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h, ShortRow.subLag]
    ring
  · ring

/-- Read two packed vectors of coarse coefficients in parallel.
A leaf multiplies the left and right digits by the respective endpoint lags. -/
def coarseDot (a : ShortRow) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, k, x, y => x % (2 ^ 96) * a.lag k + y % (2 ^ 96) * a.lag (k + 1)
  | d + 1, k, x, y =>
    if x = 0 ∧ y = 0 then 0
    else
      let b := (2 ^ 96 : ℤ) ^ (2 ^ d : ℕ)
      coarseDot a d k (x % b) (y % b) + coarseDot a d (k + 2 ^ d) (x / b) (y / b)

/-- Check the two projected coefficients in each block, splitting the
fine weights and the two smaller packed integers at matching knots. -/
def coarseMeshCheck : ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0, k, v, x, y =>
    decide
      (readMesh (fun i ↦ 32 - (i % 32 : ℕ)) 5 (32 * k) v = x % (2 ^ 96) ∧
        readMesh (fun i ↦ (i % 32 : ℕ)) 5 (32 * k) v = y % (2 ^ 96))
  | d + 1, k, v, x, y =>
    if v = 0 ∨ (x = 0 ∧ y = 0) then decide (v = 0 ∧ x = 0 ∧ y = 0)
    else
      let b := (2 ^ 96 : ℤ) ^ (2 ^ d : ℕ)
      let c := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
      coarseMeshCheck d k (v % c) (x % b) (y % b) &&
        coarseMeshCheck d (k + 2 ^ d) (v / c) (x / b) (y / b)

/-- A successful check projects every linear mesh dot product, even
for signed rows. The tree depth counts coarse rather than fine digits. -/
theorem coarse_check_sound (a : ShortRow) (d k : ℕ) (v x y : ℤ)
    (h : coarseMeshCheck d k v x y = true) :
    readMesh a.meshLag (d + 5) (32 * k) v = coarseDot a d k x y := by
  induction d generalizing k v x y with
  | zero =>
    rw [coarseMeshCheck, decide_eq_true_eq] at h
    rw [coarseDot, ← h.1, ← h.2]
    exact mesh_block a k v
  | succ d ih =>
    rw [coarseMeshCheck] at h
    rw [show d.succ + 5 = (d + 5).succ by rfl, readMesh, coarseDot]
    split at h
    · rw [decide_eq_true_eq] at h
      rw [ite_eq_left h.1, ite_eq_left h.2]
    · next hne =>
        rw [Bool.and_eq_true] at h
        have he : 32 * k + 2 ^ (d + 5) = 32 * (k + 2 ^ d) := by
          rw [pow_add, Nat.left_distrib, Nat.mul_comm 32 (2 ^ d)]
          rfl
        rw [ite_eq_right (not_or.mp hne).1, ite_eq_right (not_or.mp hne).2, he]
        exact congrArg₂ (· + ·) (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)

end PseudoPrime.PrimeTestBounds.MillerRabin
