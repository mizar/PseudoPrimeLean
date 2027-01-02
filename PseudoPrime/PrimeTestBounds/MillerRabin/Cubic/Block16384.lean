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

/-! # Packed cubic spline interval beginning at 16384 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 16385. -/
private def word16384 : ℕ :=
  eval% refinedCubicLoopPiece 16384 128 127

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16384 : refinedPackInterval 16384 128 = word16384 := by
  rw [refined_cubic_interval_eq (piece := 127) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16513. -/
private def word16512 : ℕ :=
  eval% refinedCubicLoopPiece 16512 128 128

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16512 : refinedPackInterval 16512 128 = word16512 := by
  rw [refined_cubic_interval_eq (piece := 128) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16641. -/
private def word16640 : ℕ :=
  eval% refinedCubicLoopPiece 16640 128 129

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16640 : refinedPackInterval 16640 128 = word16640 := by
  rw [refined_cubic_interval_eq (piece := 129) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16769. -/
private def word16768 : ℕ :=
  eval% refinedCubicLoopPiece 16768 128 130

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16768 : refinedPackInterval 16768 128 = word16768 := by
  rw [refined_cubic_interval_eq (piece := 130) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16897. -/
private def word16896 : ℕ :=
  eval% refinedCubicLoopPiece 16896 128 131

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16896 : refinedPackInterval 16896 128 = word16896 := by
  rw [refined_cubic_interval_eq (piece := 131) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17025. -/
private def word17024 : ℕ :=
  eval% refinedCubicLoopPiece 17024 128 132

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17024 : refinedPackInterval 17024 128 = word17024 := by
  rw [refined_cubic_interval_eq (piece := 132) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17153. -/
private def word17152 : ℕ :=
  eval% refinedCubicLoopPiece 17152 128 133

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17152 : refinedPackInterval 17152 128 = word17152 := by
  rw [refined_cubic_interval_eq (piece := 133) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17281. -/
private def word17280 : ℕ :=
  eval% refinedCubicLoopPiece 17280 128 134

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17280 : refinedPackInterval 17280 128 = word17280 := by
  rw [refined_cubic_interval_eq (piece := 134) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word16384_256 : ℕ :=
  word16384 + (2 ^ 128) ^ 128 * word16512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16384_256 : refinedPackInterval 16384 256 = word16384_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval16384,
    show 16384 + 128 = 16512 from rfl, interval16512, word16384_256]

/-- Pack consecutive certified intervals in one word. -/
private def word16640_256 : ℕ :=
  word16640 + (2 ^ 128) ^ 128 * word16768

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16640_256 : refinedPackInterval 16640 256 = word16640_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval16640,
    show 16640 + 128 = 16768 from rfl, interval16768, word16640_256]

/-- Pack consecutive certified intervals in one word. -/
private def word16384_512 : ℕ :=
  word16384_256 + (2 ^ 128) ^ 256 * word16640_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16384_512 : refinedPackInterval 16384 512 = word16384_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval16384_256,
    show 16384 + 256 = 16640 from rfl, interval16640_256, word16384_512]

/-- Pack consecutive certified intervals in one word. -/
private def word16896_256 : ℕ :=
  word16896 + (2 ^ 128) ^ 128 * word17024

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16896_256 : refinedPackInterval 16896 256 = word16896_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval16896,
    show 16896 + 128 = 17024 from rfl, interval17024, word16896_256]

/-- Pack consecutive certified intervals in one word. -/
private def word17152_256 : ℕ :=
  word17152 + (2 ^ 128) ^ 128 * word17280

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17152_256 : refinedPackInterval 17152 256 = word17152_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval17152,
    show 17152 + 128 = 17280 from rfl, interval17280, word17152_256]

/-- Pack consecutive certified intervals in one word. -/
private def word16896_512 : ℕ :=
  word16896_256 + (2 ^ 128) ^ 256 * word17152_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16896_512 : refinedPackInterval 16896 512 = word16896_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval16896_256,
    show 16896 + 256 = 17152 from rfl, interval17152_256, word16896_512]

/-- Pack consecutive certified intervals in one word. -/
private def word16384_1024 : ℕ :=
  word16384_512 + (2 ^ 128) ^ 512 * word16896_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16384_1024 : refinedPackInterval 16384 1024 = word16384_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval16384_512,
    show 16384 + 512 = 16896 from rfl, interval16896_512, word16384_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord16384 : ℕ :=
  word16384_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_16384 : refinedPackInterval 16384 1024 = cubicWord16384 :=
  interval16384_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
