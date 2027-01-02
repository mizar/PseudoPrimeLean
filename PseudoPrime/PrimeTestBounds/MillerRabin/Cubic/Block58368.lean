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

/-! # Packed cubic spline interval beginning at 58368 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 58369. -/
private def word58368 : ℕ :=
  eval% refinedCubicLoopPiece 58368 128 455

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58368 : refinedPackInterval 58368 128 = word58368 := by
  rw [refined_cubic_interval_eq (piece := 455) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58497. -/
private def word58496 : ℕ :=
  eval% refinedCubicLoopPiece 58496 128 456

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58496 : refinedPackInterval 58496 128 = word58496 := by
  rw [refined_cubic_interval_eq (piece := 456) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58625. -/
private def word58624 : ℕ :=
  eval% refinedCubicLoopPiece 58624 128 457

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58624 : refinedPackInterval 58624 128 = word58624 := by
  rw [refined_cubic_interval_eq (piece := 457) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58753. -/
private def word58752 : ℕ :=
  eval% refinedCubicLoopPiece 58752 128 458

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58752 : refinedPackInterval 58752 128 = word58752 := by
  rw [refined_cubic_interval_eq (piece := 458) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58881. -/
private def word58880 : ℕ :=
  eval% refinedCubicLoopPiece 58880 128 459

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58880 : refinedPackInterval 58880 128 = word58880 := by
  rw [refined_cubic_interval_eq (piece := 459) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59009. -/
private def word59008 : ℕ :=
  eval% refinedCubicLoopPiece 59008 128 460

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59008 : refinedPackInterval 59008 128 = word59008 := by
  rw [refined_cubic_interval_eq (piece := 460) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59137. -/
private def word59136 : ℕ :=
  eval% refinedCubicLoopPiece 59136 128 461

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59136 : refinedPackInterval 59136 128 = word59136 := by
  rw [refined_cubic_interval_eq (piece := 461) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59265. -/
private def word59264 : ℕ :=
  eval% refinedCubicLoopPiece 59264 128 462

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59264 : refinedPackInterval 59264 128 = word59264 := by
  rw [refined_cubic_interval_eq (piece := 462) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word58368_256 : ℕ :=
  word58368 + (2 ^ 128) ^ 128 * word58496

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58368_256 : refinedPackInterval 58368 256 = word58368_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval58368,
    show 58368 + 128 = 58496 from rfl, interval58496, word58368_256]

/-- Pack consecutive certified intervals in one word. -/
private def word58624_256 : ℕ :=
  word58624 + (2 ^ 128) ^ 128 * word58752

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58624_256 : refinedPackInterval 58624 256 = word58624_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval58624,
    show 58624 + 128 = 58752 from rfl, interval58752, word58624_256]

/-- Pack consecutive certified intervals in one word. -/
private def word58368_512 : ℕ :=
  word58368_256 + (2 ^ 128) ^ 256 * word58624_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58368_512 : refinedPackInterval 58368 512 = word58368_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval58368_256,
    show 58368 + 256 = 58624 from rfl, interval58624_256, word58368_512]

/-- Pack consecutive certified intervals in one word. -/
private def word58880_256 : ℕ :=
  word58880 + (2 ^ 128) ^ 128 * word59008

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58880_256 : refinedPackInterval 58880 256 = word58880_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval58880,
    show 58880 + 128 = 59008 from rfl, interval59008, word58880_256]

/-- Pack consecutive certified intervals in one word. -/
private def word59136_256 : ℕ :=
  word59136 + (2 ^ 128) ^ 128 * word59264

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59136_256 : refinedPackInterval 59136 256 = word59136_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval59136,
    show 59136 + 128 = 59264 from rfl, interval59264, word59136_256]

/-- Pack consecutive certified intervals in one word. -/
private def word58880_512 : ℕ :=
  word58880_256 + (2 ^ 128) ^ 256 * word59136_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58880_512 : refinedPackInterval 58880 512 = word58880_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval58880_256,
    show 58880 + 256 = 59136 from rfl, interval59136_256, word58880_512]

/-- Pack consecutive certified intervals in one word. -/
private def word58368_1024 : ℕ :=
  word58368_512 + (2 ^ 128) ^ 512 * word58880_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58368_1024 : refinedPackInterval 58368 1024 = word58368_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval58368_512,
    show 58368 + 512 = 58880 from rfl, interval58880_512, word58368_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord58368 : ℕ :=
  word58368_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_58368 : refinedPackInterval 58368 1024 = cubicWord58368 :=
  interval58368_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
