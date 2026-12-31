/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # Reading short windows across blocks of 1024 base-2^128 digits -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Read n digits at displacement i within the first block. Extract the low
part before shifting in a suffix, so a crossing read of at most 1024 digits
never concatenates two full blocks. An exhausted list supplies zero digits. -/
def splineWindowFrom : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, i, n =>
    if n ≤ 1024 - i then refinedDigitWindow x i n
    else
      refinedDigitWindow x i (1024 - i) +
        (2 ^ 128) ^ (1024 - i) * splineWindowFrom xs 0 (n - (1024 - i))

/-- Drop the blocks preceding the requested interval, then recover the exact
window, allowing empty requests and lengths beyond the end of the list. -/
def splineBlockWindow (xs : List ℕ) (start len : ℕ) : ℕ :=
  splineWindowFrom (xs.drop (start / 1024)) (start % 1024) len

/-- Dropping k valid base-b digits divides the full value by b^k.
Apply division by b once for each leading digit, starting at the low end. -/
theorem ofDigits_div_blocks {b : ℕ} (hb : 0 < b) {xs : List ℕ} (hx : ∀ x ∈ xs, x < b) (k : ℕ) :
    Nat.ofDigits b xs / b ^ k = Nat.ofDigits b (xs.drop k) := by
  induction k generalizing xs with
  | zero => rw [pow_zero, Nat.div_one, List.drop_zero]
  | succ k ih =>
    cases xs with
    | nil => rw [List.drop_nil, Nat.ofDigits_nil, Nat.zero_div]
    | cons x
      xs =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hx _ List.mem_cons_self), Nat.zero_add, List.drop_succ_cons]
      exact ih (fun y hy ↦ hx y (List.mem_cons_of_mem x hy))

/-- Splitting a natural residue at a power of the base recovers the low
digits and the quotient modulo the remaining power. -/
private theorem split_lane_mod (x u v : ℕ) : x % (u * v) = x % u + u * (x / u % v) := by
  rw [← Nat.mod_mul_right_div_self]
  have hd : u ∣ u * v := dvd_mul_right _ _
  rw [← Nat.mod_mod_of_dvd x hd]
  exact (Nat.mod_add_div _ _).symm

/-- Reading two consecutive windows gives the original longer window.
The high part starts at the next digit, including when the low part is empty. -/
theorem digit_window_append (word start m n : ℕ) :
    refinedDigitWindow word start (m + n) =
      refinedDigitWindow word start m + (2 ^ 128) ^ m * refinedDigitWindow word (start + m) n := by
  simp only [refinedDigitWindow, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [pow_add, split_lane_mod, Nat.div_div_eq_div_mul, pow_add]

/-- A power of the block base skips exactly 1024 digits per block.
Keep the block width symbolic when using the power identity so the window
and tail proofs do not reduce the closed power `2 ^ 131072`. -/
theorem spline_block_base_pow (k : ℕ) : splineBlockBase ^ k = (2 ^ 128 : ℕ) ^ (1024 * k) := by
  unfold splineBlockBase
  generalize (1024 : ℕ) = width
  exact (Nat.pow_mul _ _ _).symm

/-- Dividing by the displaced power first drops all complete blocks.
The remainder of the start index locates the window inside the first retained block. -/
private theorem window_after_drop {xs : List ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase)
    (start len : ℕ) :
    refinedDigitWindow (Nat.ofDigits splineBlockBase xs) start len =
      refinedDigitWindow (Nat.ofDigits splineBlockBase (xs.drop (start / 1024))) (start % 1024)
        len := by
  have he :
    (2 ^ 128 : ℕ) ^ start = splineBlockBase ^ (start / 1024) * (2 ^ 128) ^ (start % 1024) := by
    rw [spline_block_base_pow, ← Nat.pow_add, Nat.div_add_mod]
  simp only [refinedDigitWindow, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [he, ← Nat.div_div_eq_div_mul, ofDigits_div_blocks spline_block_base_pos hx]

/-- A window ending in the first block depends only on its residue.
The head is already a digit, so its own remainder is exact. -/
private theorem window_first {x : ℕ} {xs : List ℕ} {i n : ℕ} (hx : x < splineBlockBase)
    (h : i + n ≤ 1024) :
    refinedDigitWindow (Nat.ofDigits splineBlockBase (x :: xs)) i n = refinedDigitWindow x i n := by
  apply refined_digit_window_of_residue (n := 1024) _ h
  rw [Nat.ofDigits_cons, ← splineBlockBase, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- At displacement 1024 the first block drops out. The remainder starts
at displacement zero, independent of the length of the next read. -/
private theorem window_next {x : ℕ} {xs : List ℕ} (hx : ∀ y ∈ x :: xs, y < splineBlockBase)
    (n : ℕ) :
    refinedDigitWindow (Nat.ofDigits splineBlockBase (x :: xs)) 1024 n =
      refinedDigitWindow (Nat.ofDigits splineBlockBase xs) 0 n := by
  exact window_after_drop hx 1024 n

/-- Recover an arbitrary window by induction on the remaining blocks.
At a boundary, concatenate the low digits with just the requested high digits. -/
private theorem window_from_eq {xs : List ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase) (i n : ℕ)
    (hi : i ≤ 1024) :
    refinedDigitWindow (Nat.ofDigits splineBlockBase xs) i n = splineWindowFrom xs i n := by
  induction xs generalizing i n with
  | nil =>
    simp only [Nat.ofDigits_nil, refinedDigitWindow, Nat.shiftRight_eq_div_pow, Nat.zero_div,
      Nat.zero_mod, splineWindowFrom]
  | cons x xs ih =>
    have head := hx x List.mem_cons_self
    have he := Nat.add_sub_of_le hi
    rw [splineWindowFrom]
    split
    · next h => exact window_first head ((Nat.add_le_add_left h i).trans he.le)
    · next
        h =>
        have ht : ∀ y ∈ xs, y < splineBlockBase := fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
        have hs :=
          digit_window_append (Nat.ofDigits splineBlockBase (x :: xs)) i (1024 - i) (n - (1024 - i))
        rw [Nat.add_sub_of_le (Nat.lt_of_not_ge h).le, he, window_first head he.le, window_next hx,
          ih ht 0 _ (Nat.zero_le _)] at hs
        exact hs

/-- Each short read from valid blocks agrees with the corresponding digits
of the complete word. The proof uses division and splitting at block boundaries. -/
theorem spline_block_window_eq {xs : List ℕ} (hx : ∀ x ∈ xs, x < splineBlockBase) (start len : ℕ) :
    refinedDigitWindow (Nat.ofDigits splineBlockBase xs) start len =
      splineBlockWindow xs start len := by
  rw [window_after_drop hx]
  exact
    window_from_eq (fun _ h ↦ hx _ (List.mem_of_mem_drop h)) _ _
      (Nat.mod_lt _ (by decide : 0 < 1024)).le

end PseudoPrime.PrimeTestBounds.MillerRabin
