/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public meta import Lean
public meta import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import Mathlib.Tactic.Ring

/-! # Block certificate for the exact guarded spline square -/

-- Keep the candidate blocks and the large symbolic word internal to the certificate.
set_option linter.privateModule false

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Form a signed block directly from its sample digits in the candidate generator.
The balanced recursion never joins different 1024-digit blocks. -/
private meta partial def signedSampleBlock (digits : Array ℕ) (lo hi : ℕ) : ℤ :=
  if hi - lo ≤ 128 then
    ((List.range (hi - lo)).reverse).foldl
      (fun acc j ↦ ((digits[lo + j]! : ℤ) - 2000000000000000) + (2 ^ 128) * acc) 0
  else
    let mid := (lo + hi) / 2
    signedSampleBlock digits lo mid + (2 : ℤ) ^ (128 * (mid - lo)) * signedSampleBlock digits mid hi

/-- Generate candidate coefficient blocks, including the final carry. Signed diagonal
products are accumulated first, then normalized from low to high. The kernel
verifies the resulting digits against an independent polynomial recurrence. -/
private meta def coefficientData : Array ℕ :=
  Id.run do
    let digits := computedDigits
    let xs :=
      ((List.range 283).map fun i ↦
          signedSampleBlock digits (1024 * i) (min (1024 * (i + 1)) digits.size)).toArray
    let mut cols := Array.replicate 566 (0 : ℤ)
    for i in [:xs.size] do
      for j in [i:xs.size] do
        let term := xs[i]! * xs[j]!
        cols := cols.set! (i + j) (cols[i + j]! + if i == j then term else 2 * term)
    let b := (2 : ℤ) ^ 128
    let q := b ^ 1024
    let guard := (2 : ℤ) ^ 127 * ((q - 1) / (b - 1))
    let mut carry := (0 : ℤ)
    let mut result := #[]
    for i in [:cols.size] do
      let x := cols[i]! + carry + if i < 565 then guard else 0
      result := result.push (x % q).toNat
      carry := x / q
    return result.push carry.toNat

/-- Split one candidate block into balanced shifts of at most 65536 bits.
The leaves are literals of at most 16384 bits, as for the input blocks. -/
private meta partial def coefficientExpr (x width : ℕ) : Lean.Expr :=
  if width ≤ 16384 || x == 0 then Lean.mkNatLit x
  else
    let m := width / 2
    Lean.mkApp2 (Lean.mkConst ``Nat.add) (coefficientExpr (x % (1 <<< m)) m)
      (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) (coefficientExpr (x >>> m) (width - m))
        (Lean.mkNatLit m))

local elab "refinedCoefficientBlocks%" : term => do
  let parts := coefficientData.toList.map fun x ↦ coefficientExpr x (128 * 1024)
  Lean.Meta.mkListLit (Lean.mkConst ``Nat) parts

/-- The candidate contains the guarded coefficients and the explicit terminal carries.
The checks below establish both exact value and base bounds for short reads. -/
private noncomputable def coefficientBlocks : List ℕ :=
  refinedCoefficientBlocks%

/-- Take the square after subtracting the common offset in the integers.
The absolute value keeps both signs and permits a single natural square. -/
private def sampleSquare (x r : ℕ) : ℕ :=
  ((x : ℤ) - 2000000000000000 * r).natAbs ^ 2

/-- The signed square is used only for the mathematical specification. -/
private def centered : ℕ :=
  sampleSquare computedSampleWord (laneRepunit 289279)

/-- Subtract the common offset at each input position before multiplication.
The final block has just 511 samples and no offset in the unused positions. -/
private def signedInput : List ℤ :=
  blockMerge (computedInputBlocks.map Nat.cast) (blockRepeat (-2000000000000000) 282 511)

/-- The guard covers 565 complete blocks. All higher carries must be zero.
The square uses the signed input blocks, including their cross terms. -/
private def guardedProduct : List ℤ :=
  blockCarry splineBlockBase (blockMerge (blockSquare signedInput) (blockRepeat (2 ^ 127) 565 0))

/-- Compute only the columns after the requested cut, keeping the preceding
column for the signed carry. The guard uses the same cut as the product. -/
private def guardedFrom : ℕ → List ℤ
  | 0 => guardedProduct
  | n + 1 =>
    (blockCarry splineBlockBase
          (blockMerge (squareFrom signedInput n) ((blockRepeat (2 ^ 127) 565 0).drop n))).drop
      1

/-- Each local test is an equality against the corresponding suffix of the
exact product, even when a row or the guard ends inside the requested window. -/
private theorem guarded_from_eq (n : ℕ) : guardedFrom n = guardedProduct.drop n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [guardedFrom, guardedProduct, drop_block_carry _ _ n, drop_block_merge, square_from_eq]

/-- State equality of the remaining digits without exposing either list to a caller.
A suffix starts at block i and includes every terminal carry. -/
private def squareTail (i : ℕ) : Prop :=
  (coefficientBlocks.map (Nat.cast : ℕ → ℤ)).drop i = guardedProduct.drop i

/-- Joining the next k entries with an equal suffix recovers the equality at i.
Each bounded test compares the signed product before any conversion to naturals. -/
private theorem check_square_part {i : ℕ} (k : ℕ)
    (h : ((coefficientBlocks.map (Nat.cast : ℕ → ℤ)).drop i).take k = (guardedFrom i).take k)
    (t : squareTail (i + k)) : squareTail i := by
  rw [guarded_from_eq] at h
  unfold squareTail at t ⊢
  have tail :
    ((coefficientBlocks.map (Nat.cast : ℕ → ℤ)).drop i).drop k =
      (guardedProduct.drop i).drop k := by
    rw [List.drop_drop, List.drop_drop, t]
  exact
    (List.take_append_drop k _).symm.trans
      ((congrArg₂ (· ++ ·) h tail).trans (List.take_append_drop k _))

/-- Verify product blocks 480 through 566, preserving the verified suffix. -/
private theorem square_tail_480 : squareTail 480 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  unfold squareTail
  rw [← guarded_from_eq]
  decide +kernel

/-- Verify product blocks 384 through 479, preserving the verified suffix. -/
private theorem square_tail_384 : squareTail 384 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  exact square_tail_480

/-- Verify product blocks 288 through 383, preserving the verified suffix. -/
private theorem square_tail_288 : squareTail 288 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  exact square_tail_384

/-- Verify product blocks 192 through 287, preserving the verified suffix. -/
private theorem square_tail_192 : squareTail 192 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  exact square_tail_288

/-- Verify product blocks 96 through 191, preserving the verified suffix. -/
private theorem square_tail_96 : squareTail 96 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  exact square_tail_192

/-- Verify product blocks 0 through 95, preserving the verified suffix. -/
private theorem square_tail_0 : squareTail 0 := by
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  refine check_square_part 24 (by decide +kernel) ?_
  exact square_tail_96

/-- Every candidate equals the corresponding signed result, including the final carry.
No conversion to a natural number can silently clip a negative block. -/
private theorem check_guarded_product : coefficientBlocks.map Nat.cast = guardedProduct := by
  exact square_tail_0

/-- Each checked output block fits in the base for local reads. -/
private theorem coefficient_blocks_fit : ∀ x ∈ coefficientBlocks, x < splineBlockBase := by
  decide +kernel

/-- The blockwise signed input evaluates to the sample word minus the offset.
The 282 complete blocks and the shorter tail cover exactly 289279 positions. -/
private theorem eval_signed_input :
    blockEval splineBlockBase signedInput =
      (computedSampleWord : ℤ) - 2000000000000000 * laneRepunit 289279 := by
  rw [signedInput, eval_block_merge, eval_nat_blocks, eval_block_repeat, neg_mul, sub_eq_add_neg,
    computed_sample_word_eq, show 1024 * 282 + 511 = 289279 from rfl]

/-- The digit list represents the guarded square of the complete centered input.
Evaluation is symbolic, while only bounded products enter the kernel computation. -/
private theorem coefficient_blocks_eq :
    Nat.ofDigits splineBlockBase coefficientBlocks = centered + 2 ^ 127 * laneRepunit 578560 := by
  apply Int.ofNat_inj.mp
  rw [← eval_nat_blocks, check_guarded_product, guardedProduct, eval_block_carry, eval_block_merge,
    eval_block_square, eval_signed_input, eval_block_repeat, centered, sampleSquare, Nat.cast_add,
    Nat.cast_pow, Int.natAbs_sq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Read the guarded coefficients in a short interval from the verified blocks. -/
private def coefficientWindow (start len : ℕ) : ℕ :=
  splineBlockWindow coefficientBlocks start len

/-- The local guarded coefficients are precisely the selected digits of the full square. -/
private theorem coefficient_window_eq (start len : ℕ) :
    refinedDigitWindow (centered + 2 ^ 127 * laneRepunit 578560) start len =
      coefficientWindow start len := by
  rw [← coefficient_blocks_eq]
  exact spline_block_window_eq coefficient_blocks_fit start len

end PseudoPrime.PrimeTestBounds.MillerRabin
