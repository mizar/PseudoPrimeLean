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

/-! # Packed cubic spline interval beginning at 0 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 1. -/
private def word0 : ℕ :=
  eval% refinedCubicLoopPiece 0 128 0

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval0 : refinedPackInterval 0 128 = word0 := by
  rw [refined_cubic_interval_eq (piece := 0) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 129. -/
private def word128 : ℕ :=
  eval% refinedCubicLoopPiece 128 128 0

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval128 : refinedPackInterval 128 128 = word128 := by
  rw [refined_cubic_interval_eq (piece := 0) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 257. -/
private def word256 : ℕ :=
  eval% refinedCubicLoopPiece 256 128 1

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval256 : refinedPackInterval 256 128 = word256 := by
  rw [refined_cubic_interval_eq (piece := 1) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 385. -/
private def word384 : ℕ :=
  eval% refinedCubicLoopPiece 384 128 2

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval384 : refinedPackInterval 384 128 = word384 := by
  rw [refined_cubic_interval_eq (piece := 2) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 513. -/
private def word512 : ℕ :=
  eval% refinedCubicLoopPiece 512 128 3

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval512 : refinedPackInterval 512 128 = word512 := by
  rw [refined_cubic_interval_eq (piece := 3) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 641. -/
private def word640 : ℕ :=
  eval% refinedCubicLoopPiece 640 128 4

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval640 : refinedPackInterval 640 128 = word640 := by
  rw [refined_cubic_interval_eq (piece := 4) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 769. -/
private def word768 : ℕ :=
  eval% refinedCubicLoopPiece 768 128 5

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval768 : refinedPackInterval 768 128 = word768 := by
  rw [refined_cubic_interval_eq (piece := 5) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 897. -/
private def word896 : ℕ :=
  eval% refinedCubicLoopPiece 896 128 6

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval896 : refinedPackInterval 896 128 = word896 := by
  rw [refined_cubic_interval_eq (piece := 6) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word0_256 : ℕ :=
  word0 + (2 ^ 128) ^ 128 * word128

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval0_256 : refinedPackInterval 0 256 = word0_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval0,
    show 0 + 128 = 128 from rfl, interval128, word0_256]

/-- Pack consecutive certified intervals in one word. -/
private def word256_256 : ℕ :=
  word256 + (2 ^ 128) ^ 128 * word384

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval256_256 : refinedPackInterval 256 256 = word256_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval256,
    show 256 + 128 = 384 from rfl, interval384, word256_256]

/-- Pack consecutive certified intervals in one word. -/
private def word0_512 : ℕ :=
  word0_256 + (2 ^ 128) ^ 256 * word256_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval0_512 : refinedPackInterval 0 512 = word0_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval0_256,
    show 0 + 256 = 256 from rfl, interval256_256, word0_512]

/-- Pack consecutive certified intervals in one word. -/
private def word512_256 : ℕ :=
  word512 + (2 ^ 128) ^ 128 * word640

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval512_256 : refinedPackInterval 512 256 = word512_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval512,
    show 512 + 128 = 640 from rfl, interval640, word512_256]

/-- Pack consecutive certified intervals in one word. -/
private def word768_256 : ℕ :=
  word768 + (2 ^ 128) ^ 128 * word896

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval768_256 : refinedPackInterval 768 256 = word768_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval768,
    show 768 + 128 = 896 from rfl, interval896, word768_256]

/-- Pack consecutive certified intervals in one word. -/
private def word512_512 : ℕ :=
  word512_256 + (2 ^ 128) ^ 256 * word768_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval512_512 : refinedPackInterval 512 512 = word512_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval512_256,
    show 512 + 256 = 768 from rfl, interval768_256, word512_512]

/-- Pack consecutive certified intervals in one word. -/
private def word0_1024 : ℕ :=
  word0_512 + (2 ^ 128) ^ 512 * word512_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval0_1024 : refinedPackInterval 0 1024 = word0_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval0_512,
    show 0 + 512 = 512 from rfl, interval512_512, word0_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord0 : ℕ :=
  word0_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_0 : refinedPackInterval 0 1024 = cubicWord0 :=
  interval0_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
