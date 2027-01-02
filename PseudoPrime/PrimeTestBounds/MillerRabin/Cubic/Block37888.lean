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

/-! # Packed cubic spline interval beginning at 37888 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 37889. -/
private def word37888 : ℕ :=
  eval% refinedCubicLoopPiece 37888 128 295

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37888 : refinedPackInterval 37888 128 = word37888 := by
  rw [refined_cubic_interval_eq (piece := 295) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38017. -/
private def word38016 : ℕ :=
  eval% refinedCubicLoopPiece 38016 128 296

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38016 : refinedPackInterval 38016 128 = word38016 := by
  rw [refined_cubic_interval_eq (piece := 296) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38145. -/
private def word38144 : ℕ :=
  eval% refinedCubicLoopPiece 38144 128 297

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38144 : refinedPackInterval 38144 128 = word38144 := by
  rw [refined_cubic_interval_eq (piece := 297) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38273. -/
private def word38272 : ℕ :=
  eval% refinedCubicLoopPiece 38272 128 298

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38272 : refinedPackInterval 38272 128 = word38272 := by
  rw [refined_cubic_interval_eq (piece := 298) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38401. -/
private def word38400 : ℕ :=
  eval% refinedCubicLoopPiece 38400 128 299

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38400 : refinedPackInterval 38400 128 = word38400 := by
  rw [refined_cubic_interval_eq (piece := 299) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38529. -/
private def word38528 : ℕ :=
  eval% refinedCubicLoopPiece 38528 128 300

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38528 : refinedPackInterval 38528 128 = word38528 := by
  rw [refined_cubic_interval_eq (piece := 300) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38657. -/
private def word38656 : ℕ :=
  eval% refinedCubicLoopPiece 38656 128 301

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38656 : refinedPackInterval 38656 128 = word38656 := by
  rw [refined_cubic_interval_eq (piece := 301) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 38785. -/
private def word38784 : ℕ :=
  eval% refinedCubicLoopPiece 38784 128 302

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38784 : refinedPackInterval 38784 128 = word38784 := by
  rw [refined_cubic_interval_eq (piece := 302) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word37888_256 : ℕ :=
  word37888 + (2 ^ 128) ^ 128 * word38016

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37888_256 : refinedPackInterval 37888 256 = word37888_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval37888,
    show 37888 + 128 = 38016 from rfl, interval38016, word37888_256]

/-- Pack consecutive certified intervals in one word. -/
private def word38144_256 : ℕ :=
  word38144 + (2 ^ 128) ^ 128 * word38272

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38144_256 : refinedPackInterval 38144 256 = word38144_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval38144,
    show 38144 + 128 = 38272 from rfl, interval38272, word38144_256]

/-- Pack consecutive certified intervals in one word. -/
private def word37888_512 : ℕ :=
  word37888_256 + (2 ^ 128) ^ 256 * word38144_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37888_512 : refinedPackInterval 37888 512 = word37888_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval37888_256,
    show 37888 + 256 = 38144 from rfl, interval38144_256, word37888_512]

/-- Pack consecutive certified intervals in one word. -/
private def word38400_256 : ℕ :=
  word38400 + (2 ^ 128) ^ 128 * word38528

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38400_256 : refinedPackInterval 38400 256 = word38400_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval38400,
    show 38400 + 128 = 38528 from rfl, interval38528, word38400_256]

/-- Pack consecutive certified intervals in one word. -/
private def word38656_256 : ℕ :=
  word38656 + (2 ^ 128) ^ 128 * word38784

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38656_256 : refinedPackInterval 38656 256 = word38656_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval38656,
    show 38656 + 128 = 38784 from rfl, interval38784, word38656_256]

/-- Pack consecutive certified intervals in one word. -/
private def word38400_512 : ℕ :=
  word38400_256 + (2 ^ 128) ^ 256 * word38656_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38400_512 : refinedPackInterval 38400 512 = word38400_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval38400_256,
    show 38400 + 256 = 38656 from rfl, interval38656_256, word38400_512]

/-- Pack consecutive certified intervals in one word. -/
private def word37888_1024 : ℕ :=
  word37888_512 + (2 ^ 128) ^ 512 * word38400_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37888_1024 : refinedPackInterval 37888 1024 = word37888_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval37888_512,
    show 37888 + 512 = 38400 from rfl, interval38400_512, word37888_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord37888 : ℕ :=
  word37888_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_37888 : refinedPackInterval 37888 1024 = cubicWord37888 :=
  interval37888_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
