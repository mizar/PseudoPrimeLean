/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMeshDot

/-! # Binary evaluation of the direct mesh dot product -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Taking the low m digits leaves every earlier digit unchanged.
Factor the removed part by the next power above j. -/
private theorem low_digit {B : ℤ} (hb : 0 < B) {j m : ℕ} (hj : j < m) (v : ℤ) :
    v % B ^ m / B ^ j % B = v / B ^ j % B := by
  obtain ⟨u, hu⟩ := pow_dvd_pow B (Nat.succ_le_of_lt hj)
  have he : v = v % B ^ m + B ^ j * (B * (u * (v / B ^ m))) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← hu, Int.emod_add_mul_ediv]
  conv_rhs => rw [he]
  rw [Int.add_mul_ediv_left _ _ (pow_pos hb j).ne', Int.add_mul_emod_self_left]

/-- Recursively split a packed integer containing 2^k digits, beginning
at knot a. Skip empty subtrees and discard the padding beyond index 38720. -/
def readMesh (f : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, a, v => if a < 38721 then v % (2 ^ 96) * f a else 0
  | k + 1, a, v =>
    if v = 0 then 0 else
      let t := (2 ^ 96 : ℤ) ^ (2 ^ k : ℕ)
      readMesh f k a (v % t) + readMesh f k (a + 2 ^ k) (v / t)

/-- Binary splitting visits exactly the indicated consecutive digits.
The upper child divides out the lower digits and updates its starting index. -/
theorem read_mesh_eq (f : ℕ → ℤ) (k a : ℕ) (v : ℤ) :
    readMesh f k a v =
      ∑ j ∈ Finset.range (2 ^ k), if a + j < 38721 then
        v / (2 ^ 96 : ℤ) ^ j % (2 ^ 96) * f (a + j) else 0 := by
  induction k generalizing a v with
  | zero => rw [readMesh, pow_zero, Finset.sum_range_one, pow_zero, Int.ediv_one, Nat.add_zero]
  | succ k ih =>
    rw [readMesh]
    split
    · next h =>
      subst v
      simp only [Int.zero_ediv, Int.zero_emod, zero_mul, ite_self, Finset.sum_const_zero]
    · dsimp only
      rw [pow_succ (2 : ℕ) k, Nat.mul_two, Finset.sum_range_add, ih, ih]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
      · intro j hj
        rw [low_digit (by norm_num only : (0 : ℤ) < 2 ^ 96) (Finset.mem_range.mp hj)]
      · intro j _
        rw [Nat.add_assoc,
          Int.ediv_ediv_of_nonneg (pow_nonneg (by norm_num only : (0 : ℤ) ≤ 2 ^ 96) _),
          ← pow_add]

/-- Sixteen splits suffice for all 38721 knots. The padding is zero
by construction, regardless of the bits after the last knot. -/
theorem mesh_dot_read (f : ℕ → ℤ) :
    meshDot f = readMesh f 16 0 meshData.2.1 := by
  rw [read_mesh_eq]
  simp only [Nat.zero_add]
  rw [← Finset.sum_filter, meshDot]
  have he : (Finset.range (2 ^ 16)).filter (fun j ↦ j < 38721) = Finset.range 38721 := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range,
      and_iff_right_of_imp (fun h ↦ lt_trans h (by decide : 38721 < 2 ^ 16))]
  rw [he]

end PseudoPrime.PrimeTestBounds.MillerRabin
