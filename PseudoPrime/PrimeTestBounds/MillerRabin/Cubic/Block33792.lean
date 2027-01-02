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

/-! # Packed cubic spline interval beginning at 33792 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 33793. -/
private def word33792 : ℕ :=
  eval% refinedCubicLoopPiece 33792 128 263

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33792 : refinedPackInterval 33792 128 = word33792 := by
  rw [refined_cubic_interval_eq (piece := 263) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33921. -/
private def word33920 : ℕ :=
  eval% refinedCubicLoopPiece 33920 128 264

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33920 : refinedPackInterval 33920 128 = word33920 := by
  rw [refined_cubic_interval_eq (piece := 264) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34049. -/
private def word34048 : ℕ :=
  eval% refinedCubicLoopPiece 34048 128 265

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34048 : refinedPackInterval 34048 128 = word34048 := by
  rw [refined_cubic_interval_eq (piece := 265) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34177. -/
private def word34176 : ℕ :=
  eval% refinedCubicLoopPiece 34176 128 266

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34176 : refinedPackInterval 34176 128 = word34176 := by
  rw [refined_cubic_interval_eq (piece := 266) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34305. -/
private def word34304 : ℕ :=
  eval% refinedCubicLoopPiece 34304 128 267

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34304 : refinedPackInterval 34304 128 = word34304 := by
  rw [refined_cubic_interval_eq (piece := 267) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34433. -/
private def word34432 : ℕ :=
  eval% refinedCubicLoopPiece 34432 128 268

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34432 : refinedPackInterval 34432 128 = word34432 := by
  rw [refined_cubic_interval_eq (piece := 268) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34561. -/
private def word34560 : ℕ :=
  eval% refinedCubicLoopPiece 34560 128 269

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34560 : refinedPackInterval 34560 128 = word34560 := by
  rw [refined_cubic_interval_eq (piece := 269) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34689. -/
private def word34688 : ℕ :=
  eval% refinedCubicLoopPiece 34688 128 270

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34688 : refinedPackInterval 34688 128 = word34688 := by
  rw [refined_cubic_interval_eq (piece := 270) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word33792_256 : ℕ :=
  word33792 + (2 ^ 128) ^ 128 * word33920

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33792_256 : refinedPackInterval 33792 256 = word33792_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval33792,
    show 33792 + 128 = 33920 from rfl, interval33920, word33792_256]

/-- Pack consecutive certified intervals in one word. -/
private def word34048_256 : ℕ :=
  word34048 + (2 ^ 128) ^ 128 * word34176

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34048_256 : refinedPackInterval 34048 256 = word34048_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval34048,
    show 34048 + 128 = 34176 from rfl, interval34176, word34048_256]

/-- Pack consecutive certified intervals in one word. -/
private def word33792_512 : ℕ :=
  word33792_256 + (2 ^ 128) ^ 256 * word34048_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33792_512 : refinedPackInterval 33792 512 = word33792_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval33792_256,
    show 33792 + 256 = 34048 from rfl, interval34048_256, word33792_512]

/-- Pack consecutive certified intervals in one word. -/
private def word34304_256 : ℕ :=
  word34304 + (2 ^ 128) ^ 128 * word34432

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34304_256 : refinedPackInterval 34304 256 = word34304_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval34304,
    show 34304 + 128 = 34432 from rfl, interval34432, word34304_256]

/-- Pack consecutive certified intervals in one word. -/
private def word34560_256 : ℕ :=
  word34560 + (2 ^ 128) ^ 128 * word34688

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34560_256 : refinedPackInterval 34560 256 = word34560_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval34560,
    show 34560 + 128 = 34688 from rfl, interval34688, word34560_256]

/-- Pack consecutive certified intervals in one word. -/
private def word34304_512 : ℕ :=
  word34304_256 + (2 ^ 128) ^ 256 * word34560_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34304_512 : refinedPackInterval 34304 512 = word34304_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval34304_256,
    show 34304 + 256 = 34560 from rfl, interval34560_256, word34304_512]

/-- Pack consecutive certified intervals in one word. -/
private def word33792_1024 : ℕ :=
  word33792_512 + (2 ^ 128) ^ 512 * word34304_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33792_1024 : refinedPackInterval 33792 1024 = word33792_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval33792_512,
    show 33792 + 512 = 34304 from rfl, interval34304_512, word33792_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord33792 : ℕ :=
  word33792_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_33792 : refinedPackInterval 33792 1024 = cubicWord33792 :=
  interval33792_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
