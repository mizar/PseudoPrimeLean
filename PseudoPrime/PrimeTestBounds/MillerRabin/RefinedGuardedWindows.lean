/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import Mathlib.Tactic.Ring

/-! # Local bounds and second differences from certified coefficient blocks -/

-- Callers use these windows only inside their numerical certificates.
set_option linter.privateModule false

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Replacing the original guard with g changes each complete block by the
corresponding repunit multiple. The high zero blocks are retained. -/
private def adjustedBlocks (cs : List ℕ) (g : ℤ) : List ℤ :=
  blockMerge (cs.map Nat.cast) (blockRepeat (g - 2 ^ 127) 565 0)

/-- Changing the guard adds exactly the same signed amount to each coefficient.
The formula also applies to g = 0, where the blocks may be negative. -/
private theorem eval_adjusted {cs : List ℕ} {c : ℕ}
    (h : Nat.ofDigits splineBlockBase cs = c + 2 ^ 127 * laneRepunit 578560) (g : ℤ) :
    blockEval splineBlockBase (adjustedBlocks cs g) = (c : ℤ) + g * laneRepunit 578560 := by
  rw [adjustedBlocks, eval_block_merge, eval_nat_blocks, h, eval_block_repeat,
    show 1024 * 565 + 0 = 578560 from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    sub_mul, add_assoc, add_comm (_ * _) (_ - _), sub_add_cancel]

/-- The specification of the guarded second differences. This word is never
constructed when evaluating a sign check. -/
private def guardedDifferences (c : ℕ) : ℕ :=
  c * ((2 ^ 128) - 1) ^ 2 + (2 ^ 127) * laneRepunit 578562

/-- Remove the coefficient guards blockwise before multiplying by the
second-difference factor. The new guard extends two digits farther. -/
private def differenceBlocks (xs : List ℤ) : List ℤ :=
  blockCarry splineBlockBase
    (blockMerge (xs.map (((2 ^ 128 - 1 : ℤ) ^ 2) * ·)) (blockRepeat (2 ^ 127) 565 2))

/-- Move the signed second-difference factor past the symbolic square before
instantiating the integer casts. Neither packed integer needs to reduce. -/
private theorem differences_cast (c m : ℕ) :
    ((2 ^ 128 - 1 : ℤ) ^ 2) * c + 2 ^ 127 * m =
      ((c * ((2 ^ 128) - 1) ^ 2 + 2 ^ 127 * m : ℕ) : ℤ) := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by decide : (1 : ℕ) ≤ 2 ^ 128)]
  simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- The signed quotient from the previous block accounts for differences
across the boundary. Evaluation gives the full second-difference word. -/
private theorem eval_differences {xs : List ℤ} {c : ℕ}
    (he : blockEval splineBlockBase xs = (c : ℤ)) :
    blockEval splineBlockBase (differenceBlocks xs) = (guardedDifferences c : ℤ) := by
  rw [differenceBlocks, eval_block_carry, eval_block_merge, eval_block_scale, he, eval_block_repeat,
    show 1024 * 565 + 2 = 578562 from rfl]
  exact differences_cast c (laneRepunit 578562)

/-- Setting the guard to zero recovers the original signed word before taking
its second differences. The block values are allowed to be negative here. -/
private theorem eval_centered {cs : List ℕ} {c : ℕ}
    (h : Nat.ofDigits splineBlockBase cs = c + 2 ^ 127 * laneRepunit 578560) :
    blockEval splineBlockBase (adjustedBlocks cs 0) = (c : ℤ) := by
  rw [eval_adjusted h, zero_mul, add_zero]

/-- Validate that converting all signed digits to naturals preserves every digit
and that division by a block boundary is exact. -/
private def blocksFit (xs : List ℤ) : Prop :=
  ∀ x ∈ xs, 0 ≤ x ∧ x < (splineBlockBase : ℤ)

private instance (xs : List ℤ) : Decidable (blocksFit xs) := by
  unfold blocksFit
  infer_instance

/-- With valid digits, conversion to naturals preserves the value of the signed
block polynomial. Convert back entry by entry before using the evaluation identity. -/
private theorem digits_of_blocks {xs : List ℤ} (h : blocksFit xs) {word : ℕ}
    (he : blockEval splineBlockBase xs = (word : ℤ)) :
    Nat.ofDigits splineBlockBase (xs.map Int.toNat) = word := by
  apply Int.ofNat_inj.mp
  rw [← eval_nat_blocks, List.map_map, ← he]
  apply congrArg (blockEval (splineBlockBase : ℤ))
  have ht : (Nat.cast : ℕ → ℤ) ∘ Int.toNat = fun z ↦ (z.toNat : ℤ) := rfl
  rw [ht]
  exact
    (List.map_congr_left (g := id) (fun z hz ↦ Int.toNat_of_nonneg (h z hz).1)).trans
      (List.map_id xs)

/-- Each signed block fits one digit after taking its verified nonnegative value. -/
private theorem checked_blocks_fit {xs : List ℤ} (h : blocksFit xs) :
    ∀ x ∈ xs.map Int.toNat, x < splineBlockBase := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (h z hz).1]
  exact (h z hz).2

/-- The magnitude tests use the same coefficient list with a different guard.
Evaluate the change of guard symbolically before converting to natural digits. -/
private theorem adjusted_digits_eq {cs : List ℕ} {c : ℕ}
    (he : Nat.ofDigits splineBlockBase cs = c + 2 ^ 127 * laneRepunit 578560) (g : ℕ)
    (h : blocksFit (adjustedBlocks cs g)) :
    Nat.ofDigits splineBlockBase ((adjustedBlocks cs g).map Int.toNat) =
      c + g * laneRepunit 578560 := by
  apply digits_of_blocks h
  rw [eval_adjusted he, Nat.cast_add, Nat.cast_mul]

/-- Extract a window using only the checked blocks. The two equalities are applied
before specializing the block list to keep the full numeral out of conversion. -/
private theorem read_checked_blocks {xs : List ℤ} (h : blocksFit xs) {word : ℕ}
    (he : blockEval splineBlockBase xs = (word : ℤ)) (start len : ℕ) :
    refinedDigitWindow word start len = splineBlockWindow (xs.map Int.toNat) start len := by
  rw [← digits_of_blocks h he]
  exact spline_block_window_eq (checked_blocks_fit h) start len

/-- Decreasing the guard by the magnitude threshold still gives valid digits. -/
private theorem upper_guard_fit :
    blocksFit (adjustedBlocks coefficientBlocks (((2 ^ 127 - 2 ^ 114 : ℕ) : ℤ))) := by
  decide +kernel

/-- Increasing the guard by the magnitude threshold also gives valid digits. -/
private theorem lower_guard_fit :
    blocksFit (adjustedBlocks coefficientBlocks (((2 ^ 127 + 2 ^ 114 : ℕ) : ℤ))) := by
  decide +kernel

/-- Read just the second differences used by a local sign test. -/
private def differenceWindow (start len : ℕ) : ℕ :=
  splineBlockWindow ((differenceBlocks (adjustedBlocks coefficientBlocks 0)).map Int.toNat) start
    len

/-- A single carry transfer is sufficient for the checked second differences. -/
private theorem difference_blocks_fit :
    blocksFit (differenceBlocks (adjustedBlocks coefficientBlocks 0)) := by decide +kernel

/-- Checked difference windows include all cross-boundary contributions. -/
private theorem difference_window_eq (start len : ℕ) :
    refinedDigitWindow (guardedDifferences centered) start len = differenceWindow start len := by
  exact
    read_checked_blocks difference_blocks_fit
      (eval_differences (eval_centered coefficient_blocks_eq)) start len

end PseudoPrime.PrimeTestBounds.MillerRabin
