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

/-! # Packed cubic spline interval beginning at 8192 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 8193. -/
private def word8192 : ℕ :=
  eval% refinedCubicLoopPiece 8192 128 63

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8192 : refinedPackInterval 8192 128 = word8192 := by
  rw [refined_cubic_interval_eq (piece := 63) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8321. -/
private def word8320 : ℕ :=
  eval% refinedCubicLoopPiece 8320 128 64

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8320 : refinedPackInterval 8320 128 = word8320 := by
  rw [refined_cubic_interval_eq (piece := 64) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8449. -/
private def word8448 : ℕ :=
  eval% refinedCubicLoopPiece 8448 128 65

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8448 : refinedPackInterval 8448 128 = word8448 := by
  rw [refined_cubic_interval_eq (piece := 65) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8577. -/
private def word8576 : ℕ :=
  eval% refinedCubicLoopPiece 8576 128 66

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8576 : refinedPackInterval 8576 128 = word8576 := by
  rw [refined_cubic_interval_eq (piece := 66) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8705. -/
private def word8704 : ℕ :=
  eval% refinedCubicLoopPiece 8704 128 67

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8704 : refinedPackInterval 8704 128 = word8704 := by
  rw [refined_cubic_interval_eq (piece := 67) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8833. -/
private def word8832 : ℕ :=
  eval% refinedCubicLoopPiece 8832 128 68

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8832 : refinedPackInterval 8832 128 = word8832 := by
  rw [refined_cubic_interval_eq (piece := 68) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 8961. -/
private def word8960 : ℕ :=
  eval% refinedCubicLoopPiece 8960 128 69

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval8960 : refinedPackInterval 8960 128 = word8960 := by
  rw [refined_cubic_interval_eq (piece := 69) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 9089. -/
private def word9088 : ℕ :=
  eval% refinedCubicLoopPiece 9088 128 70

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval9088 : refinedPackInterval 9088 128 = word9088 := by
  rw [refined_cubic_interval_eq (piece := 70) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word8192_256 : ℕ :=
  word8192 + (2 ^ 128) ^ 128 * word8320

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8192_256 : refinedPackInterval 8192 256 = word8192_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval8192,
    show 8192 + 128 = 8320 from rfl, interval8320, word8192_256]

/-- Pack consecutive certified intervals in one word. -/
private def word8448_256 : ℕ :=
  word8448 + (2 ^ 128) ^ 128 * word8576

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8448_256 : refinedPackInterval 8448 256 = word8448_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval8448,
    show 8448 + 128 = 8576 from rfl, interval8576, word8448_256]

/-- Pack consecutive certified intervals in one word. -/
private def word8192_512 : ℕ :=
  word8192_256 + (2 ^ 128) ^ 256 * word8448_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8192_512 : refinedPackInterval 8192 512 = word8192_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval8192_256,
    show 8192 + 256 = 8448 from rfl, interval8448_256, word8192_512]

/-- Pack consecutive certified intervals in one word. -/
private def word8704_256 : ℕ :=
  word8704 + (2 ^ 128) ^ 128 * word8832

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8704_256 : refinedPackInterval 8704 256 = word8704_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval8704,
    show 8704 + 128 = 8832 from rfl, interval8832, word8704_256]

/-- Pack consecutive certified intervals in one word. -/
private def word8960_256 : ℕ :=
  word8960 + (2 ^ 128) ^ 128 * word9088

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8960_256 : refinedPackInterval 8960 256 = word8960_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval8960,
    show 8960 + 128 = 9088 from rfl, interval9088, word8960_256]

/-- Pack consecutive certified intervals in one word. -/
private def word8704_512 : ℕ :=
  word8704_256 + (2 ^ 128) ^ 256 * word8960_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8704_512 : refinedPackInterval 8704 512 = word8704_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval8704_256,
    show 8704 + 256 = 8960 from rfl, interval8960_256, word8704_512]

/-- Pack consecutive certified intervals in one word. -/
private def word8192_1024 : ℕ :=
  word8192_512 + (2 ^ 128) ^ 512 * word8704_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval8192_1024 : refinedPackInterval 8192 1024 = word8192_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval8192_512,
    show 8192 + 512 = 8704 from rfl, interval8704_512, word8192_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord8192 : ℕ :=
  word8192_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_8192 : refinedPackInterval 8192 1024 = cubicWord8192 :=
  interval8192_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
