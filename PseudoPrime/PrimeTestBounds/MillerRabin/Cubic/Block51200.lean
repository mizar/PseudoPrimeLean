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

/-! # Packed cubic spline interval beginning at 51200 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 51201. -/
private def word51200 : ℕ :=
  eval% refinedCubicLoopPiece 51200 128 399

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51200 : refinedPackInterval 51200 128 = word51200 := by
  rw [refined_cubic_interval_eq (piece := 399) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51329. -/
private def word51328 : ℕ :=
  eval% refinedCubicLoopPiece 51328 128 400

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51328 : refinedPackInterval 51328 128 = word51328 := by
  rw [refined_cubic_interval_eq (piece := 400) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51457. -/
private def word51456 : ℕ :=
  eval% refinedCubicLoopPiece 51456 128 401

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51456 : refinedPackInterval 51456 128 = word51456 := by
  rw [refined_cubic_interval_eq (piece := 401) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51585. -/
private def word51584 : ℕ :=
  eval% refinedCubicLoopPiece 51584 128 402

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51584 : refinedPackInterval 51584 128 = word51584 := by
  rw [refined_cubic_interval_eq (piece := 402) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51713. -/
private def word51712 : ℕ :=
  eval% refinedCubicLoopPiece 51712 128 403

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51712 : refinedPackInterval 51712 128 = word51712 := by
  rw [refined_cubic_interval_eq (piece := 403) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51841. -/
private def word51840 : ℕ :=
  eval% refinedCubicLoopPiece 51840 128 404

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51840 : refinedPackInterval 51840 128 = word51840 := by
  rw [refined_cubic_interval_eq (piece := 404) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51969. -/
private def word51968 : ℕ :=
  eval% refinedCubicLoopPiece 51968 128 405

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51968 : refinedPackInterval 51968 128 = word51968 := by
  rw [refined_cubic_interval_eq (piece := 405) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52097. -/
private def word52096 : ℕ :=
  eval% refinedCubicLoopPiece 52096 128 406

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52096 : refinedPackInterval 52096 128 = word52096 := by
  rw [refined_cubic_interval_eq (piece := 406) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word51200_256 : ℕ :=
  word51200 + (2 ^ 128) ^ 128 * word51328

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51200_256 : refinedPackInterval 51200 256 = word51200_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval51200,
    show 51200 + 128 = 51328 from rfl, interval51328, word51200_256]

/-- Pack consecutive certified intervals in one word. -/
private def word51456_256 : ℕ :=
  word51456 + (2 ^ 128) ^ 128 * word51584

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51456_256 : refinedPackInterval 51456 256 = word51456_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval51456,
    show 51456 + 128 = 51584 from rfl, interval51584, word51456_256]

/-- Pack consecutive certified intervals in one word. -/
private def word51200_512 : ℕ :=
  word51200_256 + (2 ^ 128) ^ 256 * word51456_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51200_512 : refinedPackInterval 51200 512 = word51200_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval51200_256,
    show 51200 + 256 = 51456 from rfl, interval51456_256, word51200_512]

/-- Pack consecutive certified intervals in one word. -/
private def word51712_256 : ℕ :=
  word51712 + (2 ^ 128) ^ 128 * word51840

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51712_256 : refinedPackInterval 51712 256 = word51712_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval51712,
    show 51712 + 128 = 51840 from rfl, interval51840, word51712_256]

/-- Pack consecutive certified intervals in one word. -/
private def word51968_256 : ℕ :=
  word51968 + (2 ^ 128) ^ 128 * word52096

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51968_256 : refinedPackInterval 51968 256 = word51968_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval51968,
    show 51968 + 128 = 52096 from rfl, interval52096, word51968_256]

/-- Pack consecutive certified intervals in one word. -/
private def word51712_512 : ℕ :=
  word51712_256 + (2 ^ 128) ^ 256 * word51968_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51712_512 : refinedPackInterval 51712 512 = word51712_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval51712_256,
    show 51712 + 256 = 51968 from rfl, interval51968_256, word51712_512]

/-- Pack consecutive certified intervals in one word. -/
private def word51200_1024 : ℕ :=
  word51200_512 + (2 ^ 128) ^ 512 * word51712_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval51200_1024 : refinedPackInterval 51200 1024 = word51200_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval51200_512,
    show 51200 + 512 = 51712 from rfl, interval51712_512, word51200_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord51200 : ℕ :=
  word51200_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_51200 : refinedPackInterval 51200 1024 = cubicWord51200 :=
  interval51200_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
