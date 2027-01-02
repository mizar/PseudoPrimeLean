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

/-! # Packed cubic spline interval beginning at 7168 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 7169. -/
private def word7168 : ℕ :=
  eval% refinedCubicLoopPiece 7168 128 55

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7168 : refinedPackInterval 7168 128 = word7168 := by
  rw [refined_cubic_interval_eq (piece := 55) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7297. -/
private def word7296 : ℕ :=
  eval% refinedCubicLoopPiece 7296 128 56

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7296 : refinedPackInterval 7296 128 = word7296 := by
  rw [refined_cubic_interval_eq (piece := 56) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7425. -/
private def word7424 : ℕ :=
  eval% refinedCubicLoopPiece 7424 128 57

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7424 : refinedPackInterval 7424 128 = word7424 := by
  rw [refined_cubic_interval_eq (piece := 57) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7553. -/
private def word7552 : ℕ :=
  eval% refinedCubicLoopPiece 7552 128 58

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7552 : refinedPackInterval 7552 128 = word7552 := by
  rw [refined_cubic_interval_eq (piece := 58) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7681. -/
private def word7680 : ℕ :=
  eval% refinedCubicLoopPiece 7680 128 59

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7680 : refinedPackInterval 7680 128 = word7680 := by
  rw [refined_cubic_interval_eq (piece := 59) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7809. -/
private def word7808 : ℕ :=
  eval% refinedCubicLoopPiece 7808 128 60

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7808 : refinedPackInterval 7808 128 = word7808 := by
  rw [refined_cubic_interval_eq (piece := 60) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7937. -/
private def word7936 : ℕ :=
  eval% refinedCubicLoopPiece 7936 128 61

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7936 : refinedPackInterval 7936 128 = word7936 := by
  rw [refined_cubic_interval_eq (piece := 61) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8065. -/
private def word8064 : ℕ :=
  eval% refinedCubicLoopPiece 8064 128 62

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8064 : refinedPackInterval 8064 128 = word8064 := by
  rw [refined_cubic_interval_eq (piece := 62) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word7168_256 : ℕ :=
  word7168 + (2 ^ 128) ^ 128 * word7296

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7168_256 : refinedPackInterval 7168 256 = word7168_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval7168,
    show 7168 + 128 = 7296 from rfl, interval7296, word7168_256]

/-- Pack consecutive certified intervals in one word. -/
private def word7424_256 : ℕ :=
  word7424 + (2 ^ 128) ^ 128 * word7552

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7424_256 : refinedPackInterval 7424 256 = word7424_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval7424,
    show 7424 + 128 = 7552 from rfl, interval7552, word7424_256]

/-- Pack consecutive certified intervals in one word. -/
private def word7168_512 : ℕ :=
  word7168_256 + (2 ^ 128) ^ 256 * word7424_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7168_512 : refinedPackInterval 7168 512 = word7168_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval7168_256,
    show 7168 + 256 = 7424 from rfl, interval7424_256, word7168_512]

/-- Pack consecutive certified intervals in one word. -/
private def word7680_256 : ℕ :=
  word7680 + (2 ^ 128) ^ 128 * word7808

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7680_256 : refinedPackInterval 7680 256 = word7680_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval7680,
    show 7680 + 128 = 7808 from rfl, interval7808, word7680_256]

/-- Pack consecutive certified intervals in one word. -/
private def word7936_256 : ℕ :=
  word7936 + (2 ^ 128) ^ 128 * word8064

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7936_256 : refinedPackInterval 7936 256 = word7936_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval7936,
    show 7936 + 128 = 8064 from rfl, interval8064, word7936_256]

/-- Pack consecutive certified intervals in one word. -/
private def word7680_512 : ℕ :=
  word7680_256 + (2 ^ 128) ^ 256 * word7936_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7680_512 : refinedPackInterval 7680 512 = word7680_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval7680_256,
    show 7680 + 256 = 7936 from rfl, interval7936_256, word7680_512]

/-- Pack consecutive certified intervals in one word. -/
private def word7168_1024 : ℕ :=
  word7168_512 + (2 ^ 128) ^ 512 * word7680_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval7168_1024 : refinedPackInterval 7168 1024 = word7168_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval7168_512,
    show 7168 + 512 = 7680 from rfl, interval7680_512, word7168_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord7168 : ℕ :=
  word7168_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_7168 : refinedPackInterval 7168 1024 = cubicWord7168 :=
  interval7168_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
