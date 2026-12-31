/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedDigitBlocks
public meta import Lean
public meta import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Candidate digits for the refined spline convolution -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the shifted spline digits in order, advancing the rounded decay once
per sample. The result is candidate data used only to construct the packed input blocks. -/
private meta def computedDigits : Array Nat :=
  Id.run do
    let mut digits := #[]
    for i in [:66560] do
      digits := digits.push (refinedCubicSample (i + 1) + 2_000_000_000_000_000).toNat
    let mut height := refinedBridgeSample
    for _ in [:222719] do
      digits := digits.push (height + 2_000_000_000_000_000).toNat
      height := refinedDecaySample height
    return digits

/-- Pack the candidate digits in `[lo, hi)` into a balanced integer expression.
Each leaf contains at most 128 digits in base `2 ^ 128`. -/
private meta partial def packedExpr (digits : Array Nat) (lo hi : Nat) : Lean.Expr :=
  if hi - lo ≤ 128 then
    let packed :=
      ((List.range (hi - lo)).reverse).foldl (fun acc j ↦ digits[lo + j]! + (acc <<< 128)) 0
    Lean.mkNatLit packed
  else
    let mid := (lo + hi) / 2
    Lean.mkApp2 (Lean.mkConst ``Nat.add) (packedExpr digits lo mid)
      (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) (packedExpr digits mid hi)
        (Lean.mkNatLit (128 * (mid - lo))))

local elab "refinedInputBlocks%" : term => do
  let digits := computedDigits
  let parts :=
    (List.range ((digits.size + 1023) / 1024)).map fun i ↦
      packedExpr digits (1024 * i) (min digits.size (1024 * (i + 1)))
  Lean.Meta.mkListLit (Lean.mkConst ``Nat) parts

/-- Store the shifted sample digits as 282 complete blocks and one final block.
The largest join inside each balanced expression shifts just 512 digits. -/
private noncomputable def computedInputBlocks : List ℕ :=
  refinedInputBlocks%

/-- All 283 input blocks fit in one base digit. This test never joins them. -/
private theorem computed_blocks_fit : ∀ x ∈ computedInputBlocks, x < splineBlockBase := by
  decide +kernel

/-- Retain the exact digit expansion as a proof. Blocking reduction of the
whole word prevents a kernel conversion from materializing discarded digits. -/
private noncomputable opaque storedWord (xs : List ℕ) :
    { n : ℕ // n = Nat.ofDigits splineBlockBase xs } :=
  ⟨_, rfl⟩

/-- The exact sample word serves only as the specification of local reads. -/
private noncomputable def computedSampleWord : ℕ :=
  (storedWord computedInputBlocks).val

/-- Recover the complete digit expansion when proving a symbolic identity. -/
private theorem computed_sample_word_eq :
    computedSampleWord = Nat.ofDigits splineBlockBase computedInputBlocks := by
  exact (storedWord computedInputBlocks).property

/-- Read the requested digits from at most two blocks for a window of at most 1024 digits. -/
private noncomputable def computedWindow (start len : ℕ) : ℕ :=
  splineBlockWindow computedInputBlocks start len

/-- A block read recovers the exact requested sample digits, including at block boundaries. -/
private theorem computed_window_eq (start len : ℕ) :
    refinedDigitWindow computedSampleWord start len = computedWindow start len := by
  rw [computed_sample_word_eq]
  exact spline_block_window_eq computed_blocks_fit start len

/-- After dropping k full blocks a bound on the remaining r digits bounds
the input. Keeping both counts symbolic avoids evaluating the full divisor. -/
private theorem input_lt_of_tail {xs : List ℕ} {k r n : ℕ} (hn : n = r + 1024 * k)
    (hx : ∀ x ∈ xs, x < splineBlockBase)
    (h : Nat.ofDigits splineBlockBase (xs.drop k) < (2 ^ 128) ^ r) :
    Nat.ofDigits splineBlockBase xs < (2 ^ 128) ^ n := by
  rw [← ofDigits_div_blocks spline_block_base_pos hx] at h
  rw [hn, Nat.pow_add, ← spline_block_base_pow]
  exact Nat.lt_mul_of_div_lt h (Nat.pow_pos spline_block_base_pos)

/-- The last input block occupies only 511 digits. The kernel checks
this block in isolation and the preceding blocks have their full width. -/
private theorem computed_input_lt : computedSampleWord < (2 ^ 128) ^ 289279 := by
  rw [computed_sample_word_eq]
  exact
    input_lt_of_tail (k := 282) (r := 511) (n := 289279) rfl computed_blocks_fit (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
