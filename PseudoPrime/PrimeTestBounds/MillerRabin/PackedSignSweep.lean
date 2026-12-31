/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedSignChecks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask

/-! # Check a long interval of sign bits by a single pass over its blocks -/

-- These checks use only the private lists in the spline certificates.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compare the sign bits in the intersection of [first, last) with the low block.
An interval beyond the block needs no shift or mask. -/
private def headSigns (s : Bool) (x first last : ℕ) : Bool :=
  if first < 1024 then
    let m := 2 ^ 127 * laneRepunit (min last 1024 - first)
    decide (((x >>> (128 * first)) &&& m) = (if s then m else 0))
  else true

/-- Traverse the list once and stop as soon as the exclusive upper bound is zero.
Every comparison uses one block, including the two partial boundary checks. -/
private def sweepSigns (s : Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, last => decide (last = 0)
  | x :: xs, first, last =>
    if last = 0 then true
    else headSigns s x first last && sweepSigns s xs (first - 1024) (last - 1024)

/-- The clipped low mask gives the specified bit at every requested low digit. -/
private theorem head_sign_bit {s : Bool} {x first last j : ℕ} (h : headSigns s x first last = true)
    (ha : first ≤ j) (hb : j < last) (hj : j < 1024) : x.testBit (128 * j + 127) = s := by
  have he : j < first + (min last 1024 - first) := by
    have hm := lt_min hb hj
    rw [Nat.add_sub_of_le (ha.trans hm.le)]
    exact hm
  simp only [headSigns, ite_eq_left (ha.trans_lt hj), decide_eq_true_eq] at h
  cases s
  · exact lane_mask_clear h ha he
  · exact lane_mask_set h ha he

/-- The last bit of any of the 1024 digits is strictly below the block boundary. -/
private theorem sign_in_head {j : ℕ} (hj : j < 1024) : 128 * j + 127 < 128 * 1024 := by
  have hk := Nat.mul_le_mul_left 128 hj
  rw [Nat.mul_succ] at hk
  exact (Nat.add_lt_add_left (by decide : 127 < 128) _).trans_le hk

/-- Dropping the low block shifts every requested high bit down by 131072.
The checked digit bound prevents the low block from contributing to that bit. -/
private theorem sweep_bits {s : Bool} {xs : List ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase)
    {first last : ℕ} (h : sweepSigns s xs first last = true) :
    ∀ j, first ≤ j → j < last → (Nat.ofDigits splineBlockBase xs).testBit (128 * j + 127) = s := by
  induction xs generalizing first last with
  | nil =>
    rw [sweepSigns, decide_eq_true_eq] at h
    exact fun j _ hb ↦ False.elim (Nat.not_lt_zero j (h ▸ hb))
  | cons x xs ih =>
    intro j ha hb
    rw [sweepSigns, ite_eq_right (Nat.ne_of_gt ((Nat.zero_le j).trans_lt hb)),
      Bool.and_eq_true] at h
    rw [List.forall_mem_cons] at hx
    have he : splineBlockBase = 2 ^ (128 * 1024) := by
      unfold splineBlockBase
      generalize (1024 : ℕ) = width
      exact (Nat.pow_mul _ _ _).symm
    have hx' := hx.1
    rw [he] at hx'
    have hbq (z : ℕ) : splineBlockBase * z + x = 2 ^ (128 * 1024) * z + x := by rw [he]
    rw [Nat.ofDigits_cons, Nat.add_comm, hbq, Nat.testBit_two_pow_mul_add _ hx']
    by_cases hj : j < 1024
    · rw [ite_eq_left (sign_in_head hj)]
      exact head_sign_bit h.1 ha hb hj
    · have hm := Nat.mul_le_mul_left 128 (Nat.le_of_not_lt hj)
      rw [ite_eq_right (Nat.not_lt_of_ge (hm.trans (Nat.le_add_right _ 127))), Nat.sub_add_comm hm,
        ← Nat.mul_sub]
      exact
        ih hx.2 h.2 _ (Nat.sub_le_sub_right ha 1024) (Nat.sub_lt_sub_right (Nat.le_of_not_lt hj) hb)

/-- A successful sweep of valid blocks implies the original interval mask equality.
The full word and its full mask appear only in the specification. -/
private theorem sweep_checked {xs : List ℕ} {word : ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase)
    (hw : Nat.ofDigits splineBlockBase xs = word) (s : Bool) {start len : ℕ}
    (h : sweepSigns s xs start (start + len) = true) :
    ((word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit len)) =
      (if s then 2 ^ 127 * laneRepunit len else 0) := by
  rw [← hw]
  exact mask_from_bits (sweep_bits hx h)

end PseudoPrime.PrimeTestBounds.MillerRabin
