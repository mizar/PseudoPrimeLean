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

/-! # Packed cubic spline interval beginning at 6144 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 6145. -/
private def word6144 : ℕ :=
  eval% refinedCubicLoopPiece 6144 128 47

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6144 : refinedPackInterval 6144 128 = word6144 := by
  rw [refined_cubic_interval_eq (piece := 47) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6273. -/
private def word6272 : ℕ :=
  eval% refinedCubicLoopPiece 6272 128 48

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6272 : refinedPackInterval 6272 128 = word6272 := by
  rw [refined_cubic_interval_eq (piece := 48) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6401. -/
private def word6400 : ℕ :=
  eval% refinedCubicLoopPiece 6400 128 49

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6400 : refinedPackInterval 6400 128 = word6400 := by
  rw [refined_cubic_interval_eq (piece := 49) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6529. -/
private def word6528 : ℕ :=
  eval% refinedCubicLoopPiece 6528 128 50

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6528 : refinedPackInterval 6528 128 = word6528 := by
  rw [refined_cubic_interval_eq (piece := 50) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6657. -/
private def word6656 : ℕ :=
  eval% refinedCubicLoopPiece 6656 128 51

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6656 : refinedPackInterval 6656 128 = word6656 := by
  rw [refined_cubic_interval_eq (piece := 51) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6785. -/
private def word6784 : ℕ :=
  eval% refinedCubicLoopPiece 6784 128 52

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6784 : refinedPackInterval 6784 128 = word6784 := by
  rw [refined_cubic_interval_eq (piece := 52) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6913. -/
private def word6912 : ℕ :=
  eval% refinedCubicLoopPiece 6912 128 53

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6912 : refinedPackInterval 6912 128 = word6912 := by
  rw [refined_cubic_interval_eq (piece := 53) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 7041. -/
private def word7040 : ℕ :=
  eval% refinedCubicLoopPiece 7040 128 54

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval7040 : refinedPackInterval 7040 128 = word7040 := by
  rw [refined_cubic_interval_eq (piece := 54) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word6144_256 : ℕ :=
  word6144 + (2 ^ 128) ^ 128 * word6272

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6144_256 : refinedPackInterval 6144 256 = word6144_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval6144,
    show 6144 + 128 = 6272 from rfl, interval6272, word6144_256]

/-- Pack consecutive certified intervals in one word. -/
private def word6400_256 : ℕ :=
  word6400 + (2 ^ 128) ^ 128 * word6528

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6400_256 : refinedPackInterval 6400 256 = word6400_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval6400,
    show 6400 + 128 = 6528 from rfl, interval6528, word6400_256]

/-- Pack consecutive certified intervals in one word. -/
private def word6144_512 : ℕ :=
  word6144_256 + (2 ^ 128) ^ 256 * word6400_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6144_512 : refinedPackInterval 6144 512 = word6144_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval6144_256,
    show 6144 + 256 = 6400 from rfl, interval6400_256, word6144_512]

/-- Pack consecutive certified intervals in one word. -/
private def word6656_256 : ℕ :=
  word6656 + (2 ^ 128) ^ 128 * word6784

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6656_256 : refinedPackInterval 6656 256 = word6656_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval6656,
    show 6656 + 128 = 6784 from rfl, interval6784, word6656_256]

/-- Pack consecutive certified intervals in one word. -/
private def word6912_256 : ℕ :=
  word6912 + (2 ^ 128) ^ 128 * word7040

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6912_256 : refinedPackInterval 6912 256 = word6912_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval6912,
    show 6912 + 128 = 7040 from rfl, interval7040, word6912_256]

/-- Pack consecutive certified intervals in one word. -/
private def word6656_512 : ℕ :=
  word6656_256 + (2 ^ 128) ^ 256 * word6912_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6656_512 : refinedPackInterval 6656 512 = word6656_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval6656_256,
    show 6656 + 256 = 6912 from rfl, interval6912_256, word6656_512]

/-- Pack consecutive certified intervals in one word. -/
private def word6144_1024 : ℕ :=
  word6144_512 + (2 ^ 128) ^ 512 * word6656_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval6144_1024 : refinedPackInterval 6144 1024 = word6144_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval6144_512,
    show 6144 + 512 = 6656 from rfl, interval6656_512, word6144_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord6144 : ℕ :=
  word6144_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_6144 : refinedPackInterval 6144 1024 = cubicWord6144 :=
  interval6144_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
