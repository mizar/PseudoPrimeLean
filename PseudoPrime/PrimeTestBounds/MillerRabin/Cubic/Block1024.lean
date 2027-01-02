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

/-! # Packed cubic spline interval beginning at 1024 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 1025. -/
private def word1024 : ℕ :=
  eval% refinedCubicLoopPiece 1024 128 7

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1024 : refinedPackInterval 1024 128 = word1024 := by
  rw [refined_cubic_interval_eq (piece := 7) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1153. -/
private def word1152 : ℕ :=
  eval% refinedCubicLoopPiece 1152 128 8

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1152 : refinedPackInterval 1152 128 = word1152 := by
  rw [refined_cubic_interval_eq (piece := 8) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1281. -/
private def word1280 : ℕ :=
  eval% refinedCubicLoopPiece 1280 128 9

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1280 : refinedPackInterval 1280 128 = word1280 := by
  rw [refined_cubic_interval_eq (piece := 9) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1409. -/
private def word1408 : ℕ :=
  eval% refinedCubicLoopPiece 1408 128 10

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1408 : refinedPackInterval 1408 128 = word1408 := by
  rw [refined_cubic_interval_eq (piece := 10) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1537. -/
private def word1536 : ℕ :=
  eval% refinedCubicLoopPiece 1536 128 11

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1536 : refinedPackInterval 1536 128 = word1536 := by
  rw [refined_cubic_interval_eq (piece := 11) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1665. -/
private def word1664 : ℕ :=
  eval% refinedCubicLoopPiece 1664 128 12

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1664 : refinedPackInterval 1664 128 = word1664 := by
  rw [refined_cubic_interval_eq (piece := 12) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1793. -/
private def word1792 : ℕ :=
  eval% refinedCubicLoopPiece 1792 128 13

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1792 : refinedPackInterval 1792 128 = word1792 := by
  rw [refined_cubic_interval_eq (piece := 13) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 1921. -/
private def word1920 : ℕ :=
  eval% refinedCubicLoopPiece 1920 128 14

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval1920 : refinedPackInterval 1920 128 = word1920 := by
  rw [refined_cubic_interval_eq (piece := 14) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word1024_256 : ℕ :=
  word1024 + (2 ^ 128) ^ 128 * word1152

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1024_256 : refinedPackInterval 1024 256 = word1024_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval1024,
    show 1024 + 128 = 1152 from rfl, interval1152, word1024_256]

/-- Pack consecutive certified intervals in one word. -/
private def word1280_256 : ℕ :=
  word1280 + (2 ^ 128) ^ 128 * word1408

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1280_256 : refinedPackInterval 1280 256 = word1280_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval1280,
    show 1280 + 128 = 1408 from rfl, interval1408, word1280_256]

/-- Pack consecutive certified intervals in one word. -/
private def word1024_512 : ℕ :=
  word1024_256 + (2 ^ 128) ^ 256 * word1280_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1024_512 : refinedPackInterval 1024 512 = word1024_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval1024_256,
    show 1024 + 256 = 1280 from rfl, interval1280_256, word1024_512]

/-- Pack consecutive certified intervals in one word. -/
private def word1536_256 : ℕ :=
  word1536 + (2 ^ 128) ^ 128 * word1664

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1536_256 : refinedPackInterval 1536 256 = word1536_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval1536,
    show 1536 + 128 = 1664 from rfl, interval1664, word1536_256]

/-- Pack consecutive certified intervals in one word. -/
private def word1792_256 : ℕ :=
  word1792 + (2 ^ 128) ^ 128 * word1920

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1792_256 : refinedPackInterval 1792 256 = word1792_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval1792,
    show 1792 + 128 = 1920 from rfl, interval1920, word1792_256]

/-- Pack consecutive certified intervals in one word. -/
private def word1536_512 : ℕ :=
  word1536_256 + (2 ^ 128) ^ 256 * word1792_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1536_512 : refinedPackInterval 1536 512 = word1536_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval1536_256,
    show 1536 + 256 = 1792 from rfl, interval1792_256, word1536_512]

/-- Pack consecutive certified intervals in one word. -/
private def word1024_1024 : ℕ :=
  word1024_512 + (2 ^ 128) ^ 512 * word1536_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval1024_1024 : refinedPackInterval 1024 1024 = word1024_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval1024_512,
    show 1024 + 512 = 1536 from rfl, interval1536_512, word1024_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord1024 : ℕ :=
  word1024_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_1024 : refinedPackInterval 1024 1024 = cubicWord1024 :=
  interval1024_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
