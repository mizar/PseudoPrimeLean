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

/-! # Packed cubic spline interval beginning at 57344 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 57345. -/
private def word57344 : ℕ :=
  eval% refinedCubicLoopPiece 57344 128 447

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57344 : refinedPackInterval 57344 128 = word57344 := by
  rw [refined_cubic_interval_eq (piece := 447) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57473. -/
private def word57472 : ℕ :=
  eval% refinedCubicLoopPiece 57472 128 448

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57472 : refinedPackInterval 57472 128 = word57472 := by
  rw [refined_cubic_interval_eq (piece := 448) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57601. -/
private def word57600 : ℕ :=
  eval% refinedCubicLoopPiece 57600 128 449

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57600 : refinedPackInterval 57600 128 = word57600 := by
  rw [refined_cubic_interval_eq (piece := 449) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57729. -/
private def word57728 : ℕ :=
  eval% refinedCubicLoopPiece 57728 128 450

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57728 : refinedPackInterval 57728 128 = word57728 := by
  rw [refined_cubic_interval_eq (piece := 450) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57857. -/
private def word57856 : ℕ :=
  eval% refinedCubicLoopPiece 57856 128 451

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57856 : refinedPackInterval 57856 128 = word57856 := by
  rw [refined_cubic_interval_eq (piece := 451) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57985. -/
private def word57984 : ℕ :=
  eval% refinedCubicLoopPiece 57984 128 452

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57984 : refinedPackInterval 57984 128 = word57984 := by
  rw [refined_cubic_interval_eq (piece := 452) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58113. -/
private def word58112 : ℕ :=
  eval% refinedCubicLoopPiece 58112 128 453

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58112 : refinedPackInterval 58112 128 = word58112 := by
  rw [refined_cubic_interval_eq (piece := 453) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 58241. -/
private def word58240 : ℕ :=
  eval% refinedCubicLoopPiece 58240 128 454

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval58240 : refinedPackInterval 58240 128 = word58240 := by
  rw [refined_cubic_interval_eq (piece := 454) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word57344_256 : ℕ :=
  word57344 + (2 ^ 128) ^ 128 * word57472

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57344_256 : refinedPackInterval 57344 256 = word57344_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval57344,
    show 57344 + 128 = 57472 from rfl, interval57472, word57344_256]

/-- Pack consecutive certified intervals in one word. -/
private def word57600_256 : ℕ :=
  word57600 + (2 ^ 128) ^ 128 * word57728

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57600_256 : refinedPackInterval 57600 256 = word57600_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval57600,
    show 57600 + 128 = 57728 from rfl, interval57728, word57600_256]

/-- Pack consecutive certified intervals in one word. -/
private def word57344_512 : ℕ :=
  word57344_256 + (2 ^ 128) ^ 256 * word57600_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57344_512 : refinedPackInterval 57344 512 = word57344_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval57344_256,
    show 57344 + 256 = 57600 from rfl, interval57600_256, word57344_512]

/-- Pack consecutive certified intervals in one word. -/
private def word57856_256 : ℕ :=
  word57856 + (2 ^ 128) ^ 128 * word57984

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57856_256 : refinedPackInterval 57856 256 = word57856_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval57856,
    show 57856 + 128 = 57984 from rfl, interval57984, word57856_256]

/-- Pack consecutive certified intervals in one word. -/
private def word58112_256 : ℕ :=
  word58112 + (2 ^ 128) ^ 128 * word58240

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval58112_256 : refinedPackInterval 58112 256 = word58112_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval58112,
    show 58112 + 128 = 58240 from rfl, interval58240, word58112_256]

/-- Pack consecutive certified intervals in one word. -/
private def word57856_512 : ℕ :=
  word57856_256 + (2 ^ 128) ^ 256 * word58112_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57856_512 : refinedPackInterval 57856 512 = word57856_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval57856_256,
    show 57856 + 256 = 58112 from rfl, interval58112_256, word57856_512]

/-- Pack consecutive certified intervals in one word. -/
private def word57344_1024 : ℕ :=
  word57344_512 + (2 ^ 128) ^ 512 * word57856_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57344_1024 : refinedPackInterval 57344 1024 = word57344_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval57344_512,
    show 57344 + 512 = 57856 from rfl, interval57856_512, word57344_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord57344 : ℕ :=
  word57344_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_57344 : refinedPackInterval 57344 1024 = cubicWord57344 :=
  interval57344_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
