/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLinearWeights
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageRead
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Projecting signed band corrections on the checked mesh pages -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If the two endpoint signs agree on a block, the minimum is a fixed
multiple of the linear function. The two checked sums then suffice. -/
private theorem band_branch (u : ℕ → ℤ) (k : ℕ) (v x y c : ℤ) (h : coarseMeshCheck 0 k v x y = true)
    (hc : ∀ j : ℕ, j < 32 → bandFree u (32 * k + j) = c * bandMesh u (32 * k + j)) :
    readMesh (bandFree u) 5 (32 * k) v = c * (x % (2 ^ 96) * u k + y % (2 ^ 96) * u (k + 1)) := by
  rw [coarseMeshCheck, decide_eq_true_eq] at h
  rw [← h.1, ← h.2, read_mesh_eq, read_mesh_eq, read_mesh_eq, Finset.sum_mul, Finset.sum_mul, ←
    Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h32 : j < 32 := Finset.mem_range.mp hj
  split
  · rw [hc j h32, bandMesh, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h32, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h32, bandBlend]
    ring
  · ring

/-- The signed value at a fine knot interpolates the endpoints with
nonnegative weights. This form supports the sign test in each leaf. -/
private theorem band_at (u : ℕ → ℤ) (k j : ℕ) (h : j < 32) :
    bandMesh u (32 * k + j) = (32 - (j : ℤ)) * u k + (j : ℤ) * u (k + 1) := by
  rw [bandMesh, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h, bandBlend]

/-- Evaluate a block of 32 fine weights. Use the projected product
when the two endpoint signs agree, and the original knots otherwise. -/
private def bandLeaf (u : ℕ → ℤ) (k : ℕ) (v x y : ℤ) : ℤ :=
  let z := x % (2 ^ 96) * u k + y % (2 ^ 96) * u (k + 1)
  if 0 ≤ u k ∧ 0 ≤ u (k + 1) then (-1) * z
  else if u k ≤ 0 ∧ u (k + 1) ≤ 0 then 3 * z else readMesh (bandFree u) 5 (32 * k) v

/-- On a checked leaf affine interpolation preserves a common sign.
The fine calculation covers a change of sign, including the last block. -/
private theorem band_leaf_eq (u : ℕ → ℤ) (k : ℕ) (v x y : ℤ)
    (h : coarseMeshCheck 0 k v x y = true) :
    readMesh (bandFree u) 5 (32 * k) v = bandLeaf u k v x y := by
  unfold bandLeaf
  dsimp only
  split
  · next hp =>
      apply band_branch _ _ _ _ _ _ h
      intro j hj
      have h32 : (j : ℤ) ≤ 32 := by exact_mod_cast hj.le
      have hz : 0 ≤ bandMesh u (32 * k + j) := by
        rw [band_at u k j hj]
        exact
          add_nonneg (mul_nonneg (sub_nonneg.mpr h32) hp.1) (mul_nonneg (Int.natCast_nonneg j) hp.2)
      rw [bandFree, neg_one_mul]
      exact min_eq_right (le_trans (neg_nonpos.mpr hz) (mul_nonneg (by norm_num only) hz))
  · split
    · next hn =>
        apply band_branch _ _ _ _ _ _ h
        intro j hj
        have h32 : (j : ℤ) ≤ 32 := by exact_mod_cast hj.le
        have hz : bandMesh u (32 * k + j) ≤ 0 := by
          rw [band_at u k j hj]
          exact
            add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h32) hn.1)
              (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j) hn.2)
        rw [bandFree]
        exact
          min_eq_left
            (le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num only) hz) (neg_nonneg.mpr hz))
    · rfl

/-- Split a page until one projected pair suffices per leaf. At zero
weight the entire contribution vanishes for every signed sequence. -/
private def bandTree (u : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, k, v, x, y => bandLeaf u k v x y
  | d + 1, k, v, x, y =>
    if v = 0 then 0
    else
      let b := (2 ^ 96 : ℤ) ^ (2 ^ d : ℕ)
      let c := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
      bandTree u d k (v % c) (x % b) (y % b) + bandTree u d (k + 2 ^ d) (v / c) (x / b) (y / b)

/-- A checked tree computes the exact minimum for its block.
Split the check and the read at the same fine index. -/
private theorem band_tree_eq (u : ℕ → ℤ) (d k : ℕ) (v x y : ℤ)
    (h : coarseMeshCheck d k v x y = true) :
    readMesh (bandFree u) (d + 5) (32 * k) v = bandTree u d k v x y := by
  induction d generalizing k v x y with
  | zero => exact band_leaf_eq u k v x y h
  | succ d ih =>
    rw [coarseMeshCheck] at h
    rw [show d.succ + 5 = (d + 5).succ by rfl, readMesh, bandTree]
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

/-- Split the page list and the two short coefficient vectors in step.
Each leaf reads at most 1024 fine weights for one signed band. -/
private def bandPages (u : ℕ → ℤ) : ℕ → ℕ → List ℤ → ℤ → ℤ → ℤ
  | 0, k, xs, x, y => bandTree u 5 k (blockEval meshPageBase xs) x y
  | d + 1, k, xs, x, y =>
    let b := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
    bandPages u d k (xs.take (2 ^ d)) (x % b) (y % b) +
      bandPages u d (k + 2 ^ (d + 5)) (xs.drop (2 ^ d)) (x / b) (y / b)

/-- For every signed sequence the page traversal equals the formal read.
Use the existing page bounds and the two certified projections. -/
private theorem band_pages_eq (u : ℕ → ℤ) (d k : ℕ) {xs : List ℤ} (x y : ℤ) (h : pagesFit xs)
    (ht : pageTests d k xs x y = true) :
    readMesh (bandFree u) (d + 5 + 5) (32 * k) (blockEval meshPageBase xs) =
      bandPages u d k xs x y := by
  induction d generalizing k xs x y with
  | zero => exact band_tree_eq u 5 k _ _ _ ht
  | succ d ih =>
    rw [pageTests, Bool.and_eq_true] at ht
    have hl := ih k _ _ (fun z hz ↦ h z (List.mem_of_mem_take hz)) ht.1
    have hu := ih _ _ _ (fun z hz ↦ h z (List.mem_of_mem_drop hz)) ht.2
    rw [read_page_pair (bandFree u) d k h, bandPages]
    exact congrArg₂ (· + ·) hl hu

/-- Compute a signed band's unrestricted score on the saved pages.
The subsequent comparisons add the gains for each covered prime base. -/
def bandFreeDot (u : ℕ → ℤ) : ℤ :=
  bandPages u 6 0 savedMeshPages coarseLeft coarseRight

/-- The signed projection gives precisely the full mesh sum for any
integer knot sequence. The passage to saved pages is symbolic. -/
theorem mesh_band_free (u : ℕ → ℤ) : meshDot (bandFree u) = bandFreeDot u := by
  rw [mesh_dot_read, mesh_data_pages]
  exact band_pages_eq u 6 0 _ _ saved_mesh_bounds weights_checked

end PseudoPrime.PrimeTestBounds.MillerRabin
