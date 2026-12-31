/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! # Sign certificates using bounded windows -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The mask selecting the high bit of each of m lanes fits the m-lane window.
Multiply the integer quotient by a smaller factor than its positive divisor. -/
private theorem sign_mask_lt (m : ℕ) : 2 ^ 127 * laneRepunit m < 2 ^ (128 * m) := by
  have h : (2 : ℕ) ^ 127 ≤ 2 ^ 128 - 1 := by decide
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) ?_
  rw [lane_repunit_eq_shift, Nat.shiftLeft_eq, one_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))

/-- An arbitrary bounded bit mask reads only the low bits of its operand. -/
private theorem mask_mod {m k : ℕ} (x : ℕ) (hk : k < 2 ^ m) : (x &&& k) = (x % 2 ^ m &&& k) := by
  rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow x hk), Nat.and_mod_two_pow, Nat.mod_eq_of_lt hk]

/-- In particular, a high-bit mask depends only on its selected window. -/
private theorem sign_mask_window (x start len : ℕ) :
    ((x >>> (128 * start)) &&& (2 ^ 127 * laneRepunit len)) =
      (refinedDigitWindow x start len &&& (2 ^ 127 * laneRepunit len)) := by
  rw [mask_mod _ (sign_mask_lt len), pow_mul, refinedDigitWindow]

/-- A set bit of the sign mask must occur at the end of some selected lane.
Peel off the low digit and shift the remaining bit index down by 128. -/
private theorem mask_bit_index {n i : ℕ} (h : (2 ^ 127 * laneRepunit n).testBit i = true) :
    ∃ j < n, i = 128 * j + 127 := by
  induction n generalizing i with
  | zero =>
    have hz : laneRepunit 0 = 0 := by decide
    rw [hz, mul_zero, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  | succ n
    ih =>
    have hd : 2 ^ 127 * laneRepunit (n + 1) = 2 ^ 128 * (2 ^ 127 * laneRepunit n) + 2 ^ 127 := by
      rw [lane_repunit_succ]
      ring
    rw [hd, Nat.testBit_two_pow_mul_add _ (by decide : 2 ^ 127 < 2 ^ 128)] at h
    by_cases hi : i < 128
    · rw [ite_eq_left hi, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨0, Nat.zero_lt_succ _, h.symm⟩
    · rw [ite_eq_right hi] at h
      obtain ⟨j, hj, he⟩ := ih h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      have hv := (Nat.sub_add_cancel (Nat.le_of_not_lt hi)).symm
      exact hv.trans ((congrArg (· + 128) he).trans (by ring))

/-- The requested bits determine the entire masked word since all other bits
of the mask are zero. The large mask on the conclusion stays symbolic. -/
private theorem mask_from_bits {word start len : ℕ} {s : Bool}
    (h : ∀ j, start ≤ j → j < start + len → word.testBit (128 * j + 127) = s) :
    ((word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit len)) =
      (if s then 2 ^ 127 * laneRepunit len else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  cases hm : (2 ^ 127 * laneRepunit len).testBit i with
  | false =>
    cases s <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_testBit, hm, Bool.and_false]
  | true =>
    obtain ⟨j, hj, hi⟩ := mask_bit_index hm
    have he : 128 * start + i = 128 * (start + j) + 127 := by rw [hi, Nat.mul_add, Nat.add_assoc]
    rw [he, h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hj _)]
    cases s <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_testBit, hm, Bool.and_true]

/-- Compare exactly the sign bits of at most 1024 consecutive lanes in each step.
The check accepts only if every bit is s and the last window reaches the requested end. -/
@[expose]
public def laneGroupCheck (read : ℕ → ℕ → ℕ) (s : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, len => decide (len = 0)
  | fuel + 1, start, len =>
    let n := min 1024 len
    let m := 2 ^ 127 * laneRepunit n
    decide ((read start n &&& m) = (if s then m else 0)) &&
      laneGroupCheck read s fuel (start + n) (len - n)

/-- Each small mask determines the corresponding bits of the original word.
Induction joins the disjoint windows without evaluating any longer mask. -/
private theorem bits_of_group {read : ℕ → ℕ → ℕ} {word : ℕ}
    (hr : ∀ i n, refinedDigitWindow word i n = read i n) (s : Bool) {fuel start len : ℕ}
    (h : laneGroupCheck read s fuel start len = true) :
    ∀ j, start ≤ j → j < start + len → word.testBit (128 * j + 127) = s := by
  induction fuel generalizing start len with
  | zero =>
    rw [laneGroupCheck, decide_eq_true_eq] at h
    rw [h, Nat.add_zero]
    exact fun _ ha hb ↦ False.elim (Nat.not_lt_of_ge ha hb)
  | succ fuel
    ih =>
    rw [laneGroupCheck, Bool.and_eq_true, decide_eq_true_eq, ← hr, ← sign_mask_window] at h
    intro j hj he
    by_cases hlt : j < start + min 1024 len
    · cases s
      · exact lane_mask_clear h.1 hj hlt
      · exact lane_mask_set h.1 hj hlt
    · apply ih h.2 j (Nat.le_of_not_lt hlt)
      rw [Nat.add_assoc, Nat.add_sub_of_le (min_le_right _ _)]
      exact he

/-- A successful block check recovers the original mask equality. The reader
must be proved correct for every starting position and window length. -/
public theorem lane_group_checked {read : ℕ → ℕ → ℕ} {word : ℕ}
    (hr : ∀ i n, refinedDigitWindow word i n = read i n) (s : Bool) (fuel : ℕ) {start len : ℕ}
    (h : laneGroupCheck read s fuel start len = true) :
    ((word >>> (128 * start)) &&& (2 ^ 127 * laneRepunit len)) =
      (if s then 2 ^ 127 * laneRepunit len else 0) := by
  exact mask_from_bits (bits_of_group hr s h)

end PseudoPrime.PrimeTestBounds.MillerRabin
