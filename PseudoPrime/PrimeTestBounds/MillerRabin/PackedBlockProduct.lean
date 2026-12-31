/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Evaluating a signed square one block at a time -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Each block of the spline input or output holds at most 1024 digits.
One block therefore fits in 131,072 bits. -/
@[expose]
public def splineBlockBase : ℕ :=
  (2 ^ 128) ^ 1024

/-- A block base is positive because it is a power of a positive integer. -/
public theorem spline_block_base_pos : 0 < splineBlockBase := by
  unfold splineBlockBase
  apply Nat.pow_pos
  exact Nat.pow_pos Nat.zero_lt_two

/-- Evaluate a list of signed block coefficients in base q, low blocks first.
The coefficients need not be reduced and may be negative. -/
private def blockEval (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + q * blockEval q xs

/-- Add two coefficient lists, padding the shorter one with zeros. This lets the
guard and input use different lengths without discarding the last carry. -/
private def blockMerge : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: blockMerge xs ys

/-- The polynomial of a padded sum evaluates to the sum of the two values.
Induction on the first input avoids constraints on the length of the second one. -/
private theorem eval_block_merge (q : ℤ) (xs ys : List ℤ) :
    blockEval q (blockMerge xs ys) = blockEval q xs + blockEval q ys := by
  induction xs generalizing ys with
  | nil => rw [blockMerge, blockEval, zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => rw [blockMerge, blockEval.eq_1, add_zero]
    | cons y ys =>
      rw [blockMerge, blockEval, ih, blockEval.eq_2, blockEval.eq_2, mul_add, add_add_add_comm]

/-- Evaluation commutes with scaling all blocks by one signed factor.
This identity applies to both raw and second-difference coefficients. -/
private theorem eval_block_scale (q d : ℤ) (xs : List ℤ) :
    blockEval q (xs.map (d * ·)) = d * blockEval q xs := by
  induction xs with
  | nil => rw [List.map_nil, blockEval, mul_zero]
  | cons x xs ih => rw [List.map_cons, blockEval, ih, blockEval.eq_2, mul_add, mul_left_comm q d]

/-- Add one row of cross products directly to the remaining square. This avoids
materializing a mapped list for every input block. -/
private def blockAcc (d : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => (d * x) :: blockAcc d xs []
  | x :: xs, y :: ys => (d * x + y) :: blockAcc d xs ys

/-- Zero padding on the right leaves all entries in the left list unchanged.
Only its outer constructor is needed. -/
private theorem block_merge_nil (xs : List ℤ) : blockMerge xs [] = xs := by cases xs <;> rfl

/-- Combining multiplication and addition retains every entry, including a
trailing part of either operand. Induct on the unscaled coefficients. -/
private theorem block_acc_eq (d : ℤ) (xs ys : List ℤ) :
    blockAcc d xs ys = blockMerge (xs.map (d * ·)) ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rw [blockAcc, ih, block_merge_nil, block_merge_nil, List.map_cons]
    | cons y ys => rw [blockAcc, ih, List.map_cons, blockMerge]

/-- A square uses one diagonal product per block and one doubled product per
unordered pair. Each recursive call shifts the square of the tail by two places. -/
private def blockSquare : List ℤ → List ℤ
  | [] => []
  | x :: xs => x ^ 2 :: blockAcc (2 * x) xs (0 :: blockSquare xs)

/-- The block recurrence computes the entire square. In particular, every product
between a block and any later block contributes twice at the appropriate digit. -/
private theorem eval_block_square (q : ℤ) (xs : List ℤ) :
    blockEval q (blockSquare xs) = blockEval q xs ^ 2 := by
  induction xs with
  | nil => rw [blockSquare, blockEval, zero_pow (by decide : 2 ≠ 0)]
  | cons x xs
    ih =>
    rw [blockSquare, blockEval, block_acc_eq, eval_block_merge, eval_block_scale, blockEval.eq_2,
      ih, blockEval.eq_2]
    ring

/-- Add the preceding quotient to the current low part and retain the final
quotient. An independent range check enforces valid digits. -/
private def pushCarry (q : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, x :: xs => (x % q + c) :: pushCarry q (x / q) xs

/-- The signed carry c contributes exactly c to the low block. Each division
splits off one digit, with Euclidean remainder even on negative inputs. -/
private theorem eval_push_carry (q c : ℤ) (xs : List ℤ) :
    blockEval q (pushCarry q c xs) = blockEval q xs + c := by
  induction xs generalizing c with
  | nil => rw [pushCarry, blockEval.eq_2, blockEval.eq_1, mul_zero, add_zero, zero_add]
  | cons x xs ih =>
    rw [pushCarry, blockEval, ih, blockEval, mul_add, add_comm (q * blockEval q xs),
      add_add_add_comm, Int.emod_add_mul_ediv, add_comm c, add_assoc]

/-- Start the carry chain with zero. Each quotient shifts by just one block. -/
private def blockCarry (q : ℤ) (xs : List ℤ) : List ℤ :=
  pushCarry q 0 xs

/-- Moving signed carries preserves the value regardless of the block sizes. -/
private theorem eval_block_carry (q : ℤ) (xs : List ℤ) :
    blockEval q (blockCarry q xs) = blockEval q xs := by rw [blockCarry, eval_push_carry, add_zero]

/-- Interpreting natural digits as integers gives the same polynomial value.
This connects signed block arithmetic with the certified window reader. -/
private theorem eval_nat_blocks (q : ℕ) (xs : List ℕ) :
    blockEval q (xs.map Nat.cast) = ((Nat.ofDigits q xs : ℕ) : ℤ) := by
  induction xs with
  | nil => rw [List.map_nil, blockEval, Nat.ofDigits_nil, Nat.cast_zero]
  | cons x xs ih => rw [List.map_cons, blockEval, ih, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul]

/-- Repeat a digit g over k complete blocks and one possibly shorter final block.
This list represents both the input offset and the output guards. -/
private def blockRepeat (g : ℤ) (k r : ℕ) : List ℤ :=
  List.replicate k (g * laneRepunit 1024) ++ [g * laneRepunit r]

/-- The geometric sum for a concatenation splits at the first block boundary. -/
private theorem block_repunit_add (n m : ℕ) :
    laneRepunit (n + m) = laneRepunit n + (2 ^ 128) ^ n * laneRepunit m := by
  rw [lane_repunit_eq_sum, lane_repunit_eq_sum, lane_repunit_eq_sum, Finset.sum_range_add]
  simp only [pow_add, Finset.mul_sum]

/-- A padded sum commutes with dropping a common number of coefficients.
This permits skipping a prefix before multiplying by the next block. -/
private theorem drop_block_merge (xs ys : List ℤ) (n : ℕ) :
    (blockMerge xs ys).drop n = blockMerge (xs.drop n) (ys.drop n) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp only [blockMerge, List.drop_nil]
    | cons x xs =>
      cases ys with
      | nil => simp only [block_merge_nil, List.drop_nil]
      | cons y ys =>
        rw [blockMerge, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, ih]

/-- Compute the square starting at column n. A row beginning at x has
one diagonal entry, then its products with the tail. The tail square
starts two columns later. No coefficient before the requested range is built. -/
private def squareFrom : List ℤ → ℕ → List ℤ
  | [], _ => []
  | x :: xs, 0 => blockSquare (x :: xs)
  | x :: xs, 1 => blockAcc (2 * x) xs (0 :: blockSquare xs)
  | x :: xs, n + 2 => blockAcc (2 * x) (xs.drop (n + 1)) (squareFrom xs n)

/-- Discarding the already checked columns in each row gives the same
suffix as the complete square. The induction retains all cross products. -/
private theorem square_from_eq (xs : List ℤ) (n : ℕ) :
    squareFrom xs n = (blockSquare xs).drop n := by
  induction xs generalizing n with
  | nil => rw [squareFrom, blockSquare, List.drop_nil]
  | cons x xs ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [squareFrom, ih, blockSquare, List.drop_succ_cons, block_acc_eq, block_acc_eq,
        drop_block_merge, ← List.map_drop, List.drop_succ_cons]

/-- A suffix after a nonempty prefix needs just the preceding quotient.
Recomputing one neighboring column recovers it even at the terminal carry. -/
private theorem drop_block_carry (q : ℤ) (xs : List ℤ) (n : ℕ) :
    (blockCarry q xs).drop (n + 1) = (blockCarry q (xs.drop n)).drop 1 := by
  suffices ∀ c : ℤ, (pushCarry q c xs).drop (n + 1) = (blockCarry q (xs.drop n)).drop 1 from this 0
  induction n generalizing xs with
  | zero =>
    intro c
    cases xs <;> rfl
  | succ n ih =>
    intro c
    cases xs with
    | nil => simp only [blockCarry, pushCarry, List.drop_nil, List.drop_succ_cons]
    | cons x xs => exact ih xs (x / q)

/-- At a page boundary the shift in the geometric sum is the block base.
Keep it symbolic even when the width of a block is numerically fixed. -/
private theorem block_repunit_step (n : ℕ) :
    laneRepunit (1024 + n) = laneRepunit 1024 + splineBlockBase * laneRepunit n := by
  unfold splineBlockBase
  rw [block_repunit_add]

/-- The blockwise guard has exactly the required number of lanes.
The last block contributes just r digits independently of the number of full blocks. -/
private theorem eval_block_repeat (g : ℤ) (k r : ℕ) :
    blockEval splineBlockBase (blockRepeat g k r) = g * laneRepunit (1024 * k + r) := by
  induction k with
  | zero =>
    rw [blockRepeat, List.replicate_zero, List.nil_append, blockEval, blockEval, mul_zero, add_zero,
      Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    rw [blockRepeat, List.replicate_succ, List.cons_append, blockEval, ← blockRepeat, ih,
      Nat.mul_succ, Nat.add_comm (1024 * k) 1024, Nat.add_assoc 1024, block_repunit_step,
      Nat.cast_add, Nat.cast_mul, mul_add, mul_left_comm g (splineBlockBase : ℤ)]

end PseudoPrime.PrimeTestBounds.MillerRabin
