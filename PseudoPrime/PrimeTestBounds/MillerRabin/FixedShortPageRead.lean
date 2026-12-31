/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortFreeMesh
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import Mathlib.Tactic.Ring

/-! # Projecting signed mesh weights without a full fine integer -/

set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A page list has no carry between 1024-digit groups. We check the
bounds after merging the separate contributions, so shared knots are covered. -/
private def pagesFit (xs : List ℤ) : Prop :=
  ∀ x ∈ xs, 0 ≤ x ∧ x < meshPageBase

/-- A value below the radix prepended to n bounded pages remains in the
next radix interval. The upper endpoint is strict since the values are integers. -/
private theorem extend_page_bounds {x y : ℤ} {n : ℕ} (hx : 0 ≤ x ∧ x < meshPageBase)
    (hy : 0 ≤ y ∧ y < meshPageBase ^ n) :
    0 ≤ x + meshPageBase * y ∧ x + meshPageBase * y < meshPageBase ^ (n + 1) := by
  refine ⟨add_nonneg hx.1 (mul_nonneg mesh_page_pos.le hy.1), ?_⟩
  rw [pow_succ']
  apply lt_of_lt_of_le (add_lt_add_left hx.2 (meshPageBase * y))
  rw [add_comm, ← mul_add_one]
  exact mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hy.2) mesh_page_pos.le

/-- Evaluating the first n bounded pages gives a valid low remainder.
The proof keeps the number of higher pages arbitrary. -/
private theorem page_take_bounds (n : ℕ) {xs : List ℤ} (h : pagesFit xs) :
    0 ≤ blockEval meshPageBase (xs.take n) ∧
      blockEval meshPageBase (xs.take n) < meshPageBase ^ n := by
  induction n generalizing xs with
  | zero =>
    rw [List.take_zero, blockEval, pow_zero]; exact ⟨le_rfl, zero_lt_one⟩
  | succ n ih =>
    cases xs with
    | nil =>
      rw [List.take_nil, blockEval]; exact ⟨le_rfl, pow_pos mesh_page_pos _⟩
    | cons x xs =>
      rw [List.take_succ_cons, blockEval]
      exact
        extend_page_bounds (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- At a cut after n pages the formal value equals the low part plus
the shifted high part, even if the high part is empty. -/
private theorem mesh_page_split (q : ℤ) (n : ℕ) (xs : List ℤ) :
    blockEval q xs = blockEval q (xs.take n) + q ^ n * blockEval q (xs.drop n) := by
  induction n generalizing xs with
  | zero => rw [List.take_zero, List.drop_zero, blockEval, pow_zero, one_mul, zero_add]
  | succ n ih =>
    cases xs with
    | nil => rw [List.take_nil, List.drop_nil, blockEval, mul_zero, zero_add]
    | cons x
      xs =>
      rw [List.take_succ_cons, List.drop_succ_cons, blockEval, blockEval, pow_succ']
      rw [ih xs]
      ring

/-- Taking and dropping a page prefix implements residue and quotient at
a formal split. No full power is evaluated for the upper tree levels. -/
private theorem mesh_page_mod_div (n : ℕ) {xs : List ℤ} (h : pagesFit xs) :
    blockEval meshPageBase xs % meshPageBase ^ n = blockEval meshPageBase (xs.take n) ∧
      blockEval meshPageBase xs / meshPageBase ^ n = blockEval meshPageBase (xs.drop n) := by
  have ht := page_take_bounds n h
  rw [mesh_page_split meshPageBase n xs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ht.1 ht.2,
    Int.add_mul_ediv_left _ _ (pow_pos mesh_page_pos n).ne', Int.ediv_eq_zero_of_lt ht.1 ht.2,
    zero_add]
  exact ⟨rfl, rfl⟩

/-- The recursive read can always be split. At zero the two smaller
reads both vanish, regardless of the starting knot. -/
private theorem read_mesh_pair (f : ℕ → ℤ) (n k : ℕ) (v : ℤ) :
    readMesh f (n + 1) k v =
      readMesh f n k (v % (2 ^ 96 : ℤ) ^ (2 ^ n : ℕ)) +
        readMesh f n (k + 2 ^ n) (v / (2 ^ 96 : ℤ) ^ (2 ^ n : ℕ)) := by
  rw [readMesh]
  split
  · next hv =>
      simp only [hv, Int.zero_emod, Int.zero_ediv, read_mesh_eq, zero_mul, ite_self,
        Finset.sum_const_zero, zero_add]
  · rfl

/-- When both projected coefficient vectors vanish, so does the dot
product at every depth. At positive depth use the existing early exit. -/
private theorem coarse_dot_zero (a : ShortRow) (n k : ℕ) : coarseDot a n k 0 0 = 0 := by
  cases n with
  | zero => rw [coarseDot, Int.zero_emod, zero_mul, zero_mul, zero_add]
  | succ n => rw [coarseDot, ite_eq_left ⟨rfl, rfl⟩]

/-- Split the projected dot product after half the coarse knots.
This also applies if both vectors are zero. -/
private theorem coarse_dot_pair (a : ShortRow) (n k : ℕ) (x y : ℤ) :
    coarseDot a (n + 1) k x y =
      let m := (2 ^ 96 : ℤ) ^ (2 ^ n : ℕ)
      coarseDot a n k (x % m) (y % m) + coarseDot a n (k + 2 ^ n) (x / m) (y / m) := by
  rw [coarseDot]
  split
  · next h => simp only [h.1, h.2, Int.zero_emod, Int.zero_ediv, coarse_dot_zero, zero_add]
  · rfl

/-- Check one group of 32 coarse intervals per page. Split only the two
short projected coefficient vectors by arithmetic at the upper levels. -/
private def pageTests : ℕ → ℕ → List ℤ → ℤ → ℤ → Bool
  | 0, k, xs, x, y => coarseMeshCheck 5 k (blockEval meshPageBase xs) x y
  | d + 1, k, xs, x, y =>
    let b := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
    pageTests d k (xs.take (2 ^ d)) (x % b) (y % b) &&
      pageTests d (k + 2 ^ (d + 5)) (xs.drop (2 ^ d)) (x / b) (y / b)

/-- Evaluate the free signs with one group of 32 coarse intervals at a time.
Each leaf uses the fine digits only when a block crosses zero. -/
private def pageFree (a : ShortRow) (r : ℕ) : ℕ → ℕ → List ℤ → ℤ → ℤ → ℤ
  | 0, k, xs, x, y => coarseFree a r 5 k (blockEval meshPageBase xs) x y
  | d + 1, k, xs, x, y =>
    let b := (2 ^ 96 : ℤ) ^ (2 ^ (d + 5) : ℕ)
    pageFree a r d k (xs.take (2 ^ d)) (x % b) (y % b) +
      pageFree a r d (k + 2 ^ (d + 5)) (xs.drop (2 ^ d)) (x / b) (y / b)

/-- Reading directly from the list of fine pages agrees with the formal
mesh read. Convert the radix and the starting knot symbolically. -/
private theorem read_page_pair (f : ℕ → ℤ) (d k : ℕ) {xs : List ℤ} (h : pagesFit xs) :
    readMesh f (d + 1 + 5 + 5) (32 * k) (blockEval meshPageBase xs) =
      readMesh f (d + 5 + 5) (32 * k) (blockEval meshPageBase (xs.take (2 ^ d))) +
        readMesh f (d + 5 + 5) (32 * (k + 2 ^ (d + 5)))
          (blockEval meshPageBase (xs.drop (2 ^ d))) := by
  have he : 32 * k + 2 ^ (d + 5 + 5) = 32 * (k + 2 ^ (d + 5)) := by
    rw [pow_add, Nat.left_distrib, Nat.mul_comm 32 (2 ^ (d + 5))]
    rfl
  have hp : (2 ^ 96 : ℤ) ^ (2 ^ (d + 5 + 5) : ℕ) = meshPageBase ^ (2 ^ d : ℕ) := by
    have hb : (2 : ℕ) ^ (d + 5 + 5) = 1024 * 2 ^ d := by
      rw [show d + 5 + 5 = d + 10 from rfl, pow_add (2 : ℕ) d, Nat.mul_comm 1024]
      rfl
    rw [hb, mesh_page_pow]
  have hz := mesh_page_mod_div (2 ^ d) h
  rw [show d + 1 + 5 + 5 = d + 5 + 5 + 1 from rfl, read_mesh_pair, hp, he, hz.1, hz.2]

/-- A successful page projection preserves both the signed linear dot
product and the exact minimum with multiplier r at every level.
Join adjacent subtrees using only the two symbolic splitting facts. -/
private theorem page_tests_sound (a : ShortRow) (r d k : ℕ) {xs : List ℤ} (x y : ℤ)
    (h : pagesFit xs) (ht : pageTests d k xs x y = true) :
    readMesh a.meshLag (d + 5 + 5) (32 * k) (blockEval meshPageBase xs) =
        coarseDot a (d + 5) k x y ∧
      readMesh (a.meshFree r) (d + 5 + 5) (32 * k) (blockEval meshPageBase xs) =
        pageFree a r d k xs x y := by
  induction d generalizing k xs x y with
  | zero => exact ⟨coarse_check_sound a 5 k _ _ _ ht, coarse_free_sound a r 5 k _ _ _ ht⟩
  | succ d ih =>
    rw [pageTests, Bool.and_eq_true] at ht
    have hl := ih k _ _ (fun z hz ↦ h z (List.mem_of_mem_take hz)) ht.1
    have hu := ih _ _ _ (fun z hz ↦ h z (List.mem_of_mem_drop hz)) ht.2
    rw [read_page_pair a.meshLag d k h, read_page_pair (a.meshFree r) d k h,
      show d.succ + 5 = (d + 5) + 1 from rfl, coarse_dot_pair, pageFree]
    exact ⟨congrArg₂ (· + ·) hl.1 hu.1, congrArg₂ (· + ·) hl.2 hu.2⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
