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

/-! # Packed cubic spline interval beginning at 50176 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 50177. -/
private def word50176 : ℕ :=
  eval% refinedCubicLoopPiece 50176 128 391

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50176 : refinedPackInterval 50176 128 = word50176 := by
  rw [refined_cubic_interval_eq (piece := 391) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50305. -/
private def word50304 : ℕ :=
  eval% refinedCubicLoopPiece 50304 128 392

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50304 : refinedPackInterval 50304 128 = word50304 := by
  rw [refined_cubic_interval_eq (piece := 392) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50433. -/
private def word50432 : ℕ :=
  eval% refinedCubicLoopPiece 50432 128 393

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50432 : refinedPackInterval 50432 128 = word50432 := by
  rw [refined_cubic_interval_eq (piece := 393) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50561. -/
private def word50560 : ℕ :=
  eval% refinedCubicLoopPiece 50560 128 394

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50560 : refinedPackInterval 50560 128 = word50560 := by
  rw [refined_cubic_interval_eq (piece := 394) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50689. -/
private def word50688 : ℕ :=
  eval% refinedCubicLoopPiece 50688 128 395

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50688 : refinedPackInterval 50688 128 = word50688 := by
  rw [refined_cubic_interval_eq (piece := 395) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50817. -/
private def word50816 : ℕ :=
  eval% refinedCubicLoopPiece 50816 128 396

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50816 : refinedPackInterval 50816 128 = word50816 := by
  rw [refined_cubic_interval_eq (piece := 396) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50945. -/
private def word50944 : ℕ :=
  eval% refinedCubicLoopPiece 50944 128 397

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50944 : refinedPackInterval 50944 128 = word50944 := by
  rw [refined_cubic_interval_eq (piece := 397) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 51073. -/
private def word51072 : ℕ :=
  eval% refinedCubicLoopPiece 51072 128 398

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval51072 : refinedPackInterval 51072 128 = word51072 := by
  rw [refined_cubic_interval_eq (piece := 398) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word50176_256 : ℕ :=
  word50176 + (2 ^ 128) ^ 128 * word50304

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50176_256 : refinedPackInterval 50176 256 = word50176_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval50176,
    show 50176 + 128 = 50304 from rfl, interval50304, word50176_256]

/-- Pack consecutive certified intervals in one word. -/
private def word50432_256 : ℕ :=
  word50432 + (2 ^ 128) ^ 128 * word50560

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50432_256 : refinedPackInterval 50432 256 = word50432_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval50432,
    show 50432 + 128 = 50560 from rfl, interval50560, word50432_256]

/-- Pack consecutive certified intervals in one word. -/
private def word50176_512 : ℕ :=
  word50176_256 + (2 ^ 128) ^ 256 * word50432_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50176_512 : refinedPackInterval 50176 512 = word50176_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval50176_256,
    show 50176 + 256 = 50432 from rfl, interval50432_256, word50176_512]

/-- Pack consecutive certified intervals in one word. -/
private def word50688_256 : ℕ :=
  word50688 + (2 ^ 128) ^ 128 * word50816

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50688_256 : refinedPackInterval 50688 256 = word50688_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval50688,
    show 50688 + 128 = 50816 from rfl, interval50816, word50688_256]

/-- Pack consecutive certified intervals in one word. -/
private def word50944_256 : ℕ :=
  word50944 + (2 ^ 128) ^ 128 * word51072

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50944_256 : refinedPackInterval 50944 256 = word50944_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval50944,
    show 50944 + 128 = 51072 from rfl, interval51072, word50944_256]

/-- Pack consecutive certified intervals in one word. -/
private def word50688_512 : ℕ :=
  word50688_256 + (2 ^ 128) ^ 256 * word50944_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50688_512 : refinedPackInterval 50688 512 = word50688_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval50688_256,
    show 50688 + 256 = 50944 from rfl, interval50944_256, word50688_512]

/-- Pack consecutive certified intervals in one word. -/
private def word50176_1024 : ℕ :=
  word50176_512 + (2 ^ 128) ^ 512 * word50688_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval50176_1024 : refinedPackInterval 50176 1024 = word50176_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval50176_512,
    show 50176 + 512 = 50688 from rfl, interval50688_512, word50176_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord50176 : ℕ :=
  word50176_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_50176 : refinedPackInterval 50176 1024 = cubicWord50176 :=
  interval50176_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
