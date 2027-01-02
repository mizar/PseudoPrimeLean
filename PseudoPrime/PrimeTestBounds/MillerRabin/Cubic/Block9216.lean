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

/-! # Packed cubic spline interval beginning at 9216 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 9217. -/
private def word9216 : ℕ :=
  eval% refinedCubicLoopPiece 9216 128 71

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9216 : refinedPackInterval 9216 128 = word9216 := by
  rw [refined_cubic_interval_eq (piece := 71) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9345. -/
private def word9344 : ℕ :=
  eval% refinedCubicLoopPiece 9344 128 72

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9344 : refinedPackInterval 9344 128 = word9344 := by
  rw [refined_cubic_interval_eq (piece := 72) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9473. -/
private def word9472 : ℕ :=
  eval% refinedCubicLoopPiece 9472 128 73

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9472 : refinedPackInterval 9472 128 = word9472 := by
  rw [refined_cubic_interval_eq (piece := 73) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9601. -/
private def word9600 : ℕ :=
  eval% refinedCubicLoopPiece 9600 128 74

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9600 : refinedPackInterval 9600 128 = word9600 := by
  rw [refined_cubic_interval_eq (piece := 74) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9729. -/
private def word9728 : ℕ :=
  eval% refinedCubicLoopPiece 9728 128 75

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9728 : refinedPackInterval 9728 128 = word9728 := by
  rw [refined_cubic_interval_eq (piece := 75) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9857. -/
private def word9856 : ℕ :=
  eval% refinedCubicLoopPiece 9856 128 76

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9856 : refinedPackInterval 9856 128 = word9856 := by
  rw [refined_cubic_interval_eq (piece := 76) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9985. -/
private def word9984 : ℕ :=
  eval% refinedCubicLoopPiece 9984 128 77

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9984 : refinedPackInterval 9984 128 = word9984 := by
  rw [refined_cubic_interval_eq (piece := 77) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10113. -/
private def word10112 : ℕ :=
  eval% refinedCubicLoopPiece 10112 128 78

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10112 : refinedPackInterval 10112 128 = word10112 := by
  rw [refined_cubic_interval_eq (piece := 78) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word9216_256 : ℕ :=
  word9216 + (2 ^ 128) ^ 128 * word9344

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9216_256 : refinedPackInterval 9216 256 = word9216_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval9216,
    show 9216 + 128 = 9344 from rfl, interval9344, word9216_256]

/-- Pack consecutive certified intervals in one word. -/
private def word9472_256 : ℕ :=
  word9472 + (2 ^ 128) ^ 128 * word9600

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9472_256 : refinedPackInterval 9472 256 = word9472_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval9472,
    show 9472 + 128 = 9600 from rfl, interval9600, word9472_256]

/-- Pack consecutive certified intervals in one word. -/
private def word9216_512 : ℕ :=
  word9216_256 + (2 ^ 128) ^ 256 * word9472_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9216_512 : refinedPackInterval 9216 512 = word9216_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval9216_256,
    show 9216 + 256 = 9472 from rfl, interval9472_256, word9216_512]

/-- Pack consecutive certified intervals in one word. -/
private def word9728_256 : ℕ :=
  word9728 + (2 ^ 128) ^ 128 * word9856

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9728_256 : refinedPackInterval 9728 256 = word9728_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval9728,
    show 9728 + 128 = 9856 from rfl, interval9856, word9728_256]

/-- Pack consecutive certified intervals in one word. -/
private def word9984_256 : ℕ :=
  word9984 + (2 ^ 128) ^ 128 * word10112

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9984_256 : refinedPackInterval 9984 256 = word9984_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval9984,
    show 9984 + 128 = 10112 from rfl, interval10112, word9984_256]

/-- Pack consecutive certified intervals in one word. -/
private def word9728_512 : ℕ :=
  word9728_256 + (2 ^ 128) ^ 256 * word9984_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9728_512 : refinedPackInterval 9728 512 = word9728_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval9728_256,
    show 9728 + 256 = 9984 from rfl, interval9984_256, word9728_512]

/-- Pack consecutive certified intervals in one word. -/
private def word9216_1024 : ℕ :=
  word9216_512 + (2 ^ 128) ^ 512 * word9728_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval9216_1024 : refinedPackInterval 9216 1024 = word9216_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval9216_512,
    show 9216 + 512 = 9728 from rfl, interval9728_512, word9216_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord9216 : ℕ :=
  word9216_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_9216 : refinedPackInterval 9216 1024 = cubicWord9216 :=
  interval9216_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
