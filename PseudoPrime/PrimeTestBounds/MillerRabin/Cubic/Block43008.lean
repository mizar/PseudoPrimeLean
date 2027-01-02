/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
meta import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
import Mathlib.Tactic.Eval

/-! # Packed cubic spline interval beginning at 43008 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 43009. -/
private def word43008 : ℕ :=
  eval% refinedCubicLoopPiece 43008 128 335

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43008 : refinedPackInterval 43008 128 = word43008 := by
  rw [refined_cubic_interval_eq (piece := 335) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43137. -/
private def word43136 : ℕ :=
  eval% refinedCubicLoopPiece 43136 128 336

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43136 : refinedPackInterval 43136 128 = word43136 := by
  rw [refined_cubic_interval_eq (piece := 336) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43265. -/
private def word43264 : ℕ :=
  eval% refinedCubicLoopPiece 43264 128 337

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43264 : refinedPackInterval 43264 128 = word43264 := by
  rw [refined_cubic_interval_eq (piece := 337) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43393. -/
private def word43392 : ℕ :=
  eval% refinedCubicLoopPiece 43392 128 338

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43392 : refinedPackInterval 43392 128 = word43392 := by
  rw [refined_cubic_interval_eq (piece := 338) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43521. -/
private def word43520 : ℕ :=
  eval% refinedCubicLoopPiece 43520 128 339

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43520 : refinedPackInterval 43520 128 = word43520 := by
  rw [refined_cubic_interval_eq (piece := 339) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43649. -/
private def word43648 : ℕ :=
  eval% refinedCubicLoopPiece 43648 128 340

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43648 : refinedPackInterval 43648 128 = word43648 := by
  rw [refined_cubic_interval_eq (piece := 340) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43777. -/
private def word43776 : ℕ :=
  eval% refinedCubicLoopPiece 43776 128 341

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43776 : refinedPackInterval 43776 128 = word43776 := by
  rw [refined_cubic_interval_eq (piece := 341) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 43905. -/
private def word43904 : ℕ :=
  eval% refinedCubicLoopPiece 43904 128 342

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval43904 : refinedPackInterval 43904 128 = word43904 := by
  rw [refined_cubic_interval_eq (piece := 342) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word43008_256 : ℕ :=
  word43008 + (2 ^ 128) ^ 128 * word43136

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43008_256 : refinedPackInterval 43008 256 = word43008_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval43008,
    show 43008 + 128 = 43136 from rfl, interval43136, word43008_256]

/-- Pack consecutive certified intervals in one word. -/
private def word43264_256 : ℕ :=
  word43264 + (2 ^ 128) ^ 128 * word43392

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43264_256 : refinedPackInterval 43264 256 = word43264_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval43264,
    show 43264 + 128 = 43392 from rfl, interval43392, word43264_256]

/-- Pack consecutive certified intervals in one word. -/
private def word43008_512 : ℕ :=
  word43008_256 + (2 ^ 128) ^ 256 * word43264_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43008_512 : refinedPackInterval 43008 512 = word43008_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval43008_256,
    show 43008 + 256 = 43264 from rfl, interval43264_256, word43008_512]

/-- Pack consecutive certified intervals in one word. -/
private def word43520_256 : ℕ :=
  word43520 + (2 ^ 128) ^ 128 * word43648

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43520_256 : refinedPackInterval 43520 256 = word43520_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval43520,
    show 43520 + 128 = 43648 from rfl, interval43648, word43520_256]

/-- Pack consecutive certified intervals in one word. -/
private def word43776_256 : ℕ :=
  word43776 + (2 ^ 128) ^ 128 * word43904

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43776_256 : refinedPackInterval 43776 256 = word43776_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval43776,
    show 43776 + 128 = 43904 from rfl, interval43904, word43776_256]

/-- Pack consecutive certified intervals in one word. -/
private def word43520_512 : ℕ :=
  word43520_256 + (2 ^ 128) ^ 256 * word43776_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43520_512 : refinedPackInterval 43520 512 = word43520_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval43520_256,
    show 43520 + 256 = 43776 from rfl, interval43776_256, word43520_512]

/-- Pack consecutive certified intervals in one word. -/
private def word43008_1024 : ℕ :=
  word43008_512 + (2 ^ 128) ^ 512 * word43520_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval43008_1024 : refinedPackInterval 43008 1024 = word43008_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval43008_512,
    show 43008 + 512 = 43520 from rfl, interval43520_512, word43008_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord43008 : ℕ :=
  word43008_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_43008 : refinedPackInterval 43008 1024 = cubicWord43008 :=
  interval43008_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
