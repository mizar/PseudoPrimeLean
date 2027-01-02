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

/-! # Packed cubic spline interval beginning at 22528 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 22529. -/
private def word22528 : ℕ :=
  eval% refinedCubicLoopPiece 22528 128 175

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22528 : refinedPackInterval 22528 128 = word22528 := by
  rw [refined_cubic_interval_eq (piece := 175) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22657. -/
private def word22656 : ℕ :=
  eval% refinedCubicLoopPiece 22656 128 176

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22656 : refinedPackInterval 22656 128 = word22656 := by
  rw [refined_cubic_interval_eq (piece := 176) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22785. -/
private def word22784 : ℕ :=
  eval% refinedCubicLoopPiece 22784 128 177

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22784 : refinedPackInterval 22784 128 = word22784 := by
  rw [refined_cubic_interval_eq (piece := 177) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22913. -/
private def word22912 : ℕ :=
  eval% refinedCubicLoopPiece 22912 128 178

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22912 : refinedPackInterval 22912 128 = word22912 := by
  rw [refined_cubic_interval_eq (piece := 178) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23041. -/
private def word23040 : ℕ :=
  eval% refinedCubicLoopPiece 23040 128 179

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23040 : refinedPackInterval 23040 128 = word23040 := by
  rw [refined_cubic_interval_eq (piece := 179) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23169. -/
private def word23168 : ℕ :=
  eval% refinedCubicLoopPiece 23168 128 180

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23168 : refinedPackInterval 23168 128 = word23168 := by
  rw [refined_cubic_interval_eq (piece := 180) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23297. -/
private def word23296 : ℕ :=
  eval% refinedCubicLoopPiece 23296 128 181

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23296 : refinedPackInterval 23296 128 = word23296 := by
  rw [refined_cubic_interval_eq (piece := 181) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23425. -/
private def word23424 : ℕ :=
  eval% refinedCubicLoopPiece 23424 128 182

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23424 : refinedPackInterval 23424 128 = word23424 := by
  rw [refined_cubic_interval_eq (piece := 182) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word22528_256 : ℕ :=
  word22528 + (2 ^ 128) ^ 128 * word22656

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22528_256 : refinedPackInterval 22528 256 = word22528_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval22528,
    show 22528 + 128 = 22656 from rfl, interval22656, word22528_256]

/-- Pack consecutive certified intervals in one word. -/
private def word22784_256 : ℕ :=
  word22784 + (2 ^ 128) ^ 128 * word22912

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22784_256 : refinedPackInterval 22784 256 = word22784_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval22784,
    show 22784 + 128 = 22912 from rfl, interval22912, word22784_256]

/-- Pack consecutive certified intervals in one word. -/
private def word22528_512 : ℕ :=
  word22528_256 + (2 ^ 128) ^ 256 * word22784_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22528_512 : refinedPackInterval 22528 512 = word22528_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval22528_256,
    show 22528 + 256 = 22784 from rfl, interval22784_256, word22528_512]

/-- Pack consecutive certified intervals in one word. -/
private def word23040_256 : ℕ :=
  word23040 + (2 ^ 128) ^ 128 * word23168

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23040_256 : refinedPackInterval 23040 256 = word23040_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval23040,
    show 23040 + 128 = 23168 from rfl, interval23168, word23040_256]

/-- Pack consecutive certified intervals in one word. -/
private def word23296_256 : ℕ :=
  word23296 + (2 ^ 128) ^ 128 * word23424

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23296_256 : refinedPackInterval 23296 256 = word23296_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval23296,
    show 23296 + 128 = 23424 from rfl, interval23424, word23296_256]

/-- Pack consecutive certified intervals in one word. -/
private def word23040_512 : ℕ :=
  word23040_256 + (2 ^ 128) ^ 256 * word23296_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23040_512 : refinedPackInterval 23040 512 = word23040_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval23040_256,
    show 23040 + 256 = 23296 from rfl, interval23296_256, word23040_512]

/-- Pack consecutive certified intervals in one word. -/
private def word22528_1024 : ℕ :=
  word22528_512 + (2 ^ 128) ^ 512 * word23040_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22528_1024 : refinedPackInterval 22528 1024 = word22528_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval22528_512,
    show 22528 + 512 = 23040 from rfl, interval23040_512, word22528_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord22528 : ℕ :=
  word22528_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_22528 : refinedPackInterval 22528 1024 = cubicWord22528 :=
  interval22528_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
