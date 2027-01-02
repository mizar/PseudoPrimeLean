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

/-! # Packed cubic spline interval beginning at 27648 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 27649. -/
private def word27648 : ℕ :=
  eval% refinedCubicLoopPiece 27648 128 215

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27648 : refinedPackInterval 27648 128 = word27648 := by
  rw [refined_cubic_interval_eq (piece := 215) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27777. -/
private def word27776 : ℕ :=
  eval% refinedCubicLoopPiece 27776 128 216

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27776 : refinedPackInterval 27776 128 = word27776 := by
  rw [refined_cubic_interval_eq (piece := 216) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27905. -/
private def word27904 : ℕ :=
  eval% refinedCubicLoopPiece 27904 128 217

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27904 : refinedPackInterval 27904 128 = word27904 := by
  rw [refined_cubic_interval_eq (piece := 217) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28033. -/
private def word28032 : ℕ :=
  eval% refinedCubicLoopPiece 28032 128 218

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28032 : refinedPackInterval 28032 128 = word28032 := by
  rw [refined_cubic_interval_eq (piece := 218) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28161. -/
private def word28160 : ℕ :=
  eval% refinedCubicLoopPiece 28160 128 219

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28160 : refinedPackInterval 28160 128 = word28160 := by
  rw [refined_cubic_interval_eq (piece := 219) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28289. -/
private def word28288 : ℕ :=
  eval% refinedCubicLoopPiece 28288 128 220

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28288 : refinedPackInterval 28288 128 = word28288 := by
  rw [refined_cubic_interval_eq (piece := 220) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28417. -/
private def word28416 : ℕ :=
  eval% refinedCubicLoopPiece 28416 128 221

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28416 : refinedPackInterval 28416 128 = word28416 := by
  rw [refined_cubic_interval_eq (piece := 221) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28545. -/
private def word28544 : ℕ :=
  eval% refinedCubicLoopPiece 28544 128 222

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28544 : refinedPackInterval 28544 128 = word28544 := by
  rw [refined_cubic_interval_eq (piece := 222) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word27648_256 : ℕ :=
  word27648 + (2 ^ 128) ^ 128 * word27776

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27648_256 : refinedPackInterval 27648 256 = word27648_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval27648,
    show 27648 + 128 = 27776 from rfl, interval27776, word27648_256]

/-- Pack consecutive certified intervals in one word. -/
private def word27904_256 : ℕ :=
  word27904 + (2 ^ 128) ^ 128 * word28032

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27904_256 : refinedPackInterval 27904 256 = word27904_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval27904,
    show 27904 + 128 = 28032 from rfl, interval28032, word27904_256]

/-- Pack consecutive certified intervals in one word. -/
private def word27648_512 : ℕ :=
  word27648_256 + (2 ^ 128) ^ 256 * word27904_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27648_512 : refinedPackInterval 27648 512 = word27648_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval27648_256,
    show 27648 + 256 = 27904 from rfl, interval27904_256, word27648_512]

/-- Pack consecutive certified intervals in one word. -/
private def word28160_256 : ℕ :=
  word28160 + (2 ^ 128) ^ 128 * word28288

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28160_256 : refinedPackInterval 28160 256 = word28160_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval28160,
    show 28160 + 128 = 28288 from rfl, interval28288, word28160_256]

/-- Pack consecutive certified intervals in one word. -/
private def word28416_256 : ℕ :=
  word28416 + (2 ^ 128) ^ 128 * word28544

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28416_256 : refinedPackInterval 28416 256 = word28416_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval28416,
    show 28416 + 128 = 28544 from rfl, interval28544, word28416_256]

/-- Pack consecutive certified intervals in one word. -/
private def word28160_512 : ℕ :=
  word28160_256 + (2 ^ 128) ^ 256 * word28416_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28160_512 : refinedPackInterval 28160 512 = word28160_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval28160_256,
    show 28160 + 256 = 28416 from rfl, interval28416_256, word28160_512]

/-- Pack consecutive certified intervals in one word. -/
private def word27648_1024 : ℕ :=
  word27648_512 + (2 ^ 128) ^ 512 * word28160_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27648_1024 : refinedPackInterval 27648 1024 = word27648_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval27648_512,
    show 27648 + 512 = 28160 from rfl, interval28160_512, word27648_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord27648 : ℕ :=
  word27648_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_27648 : refinedPackInterval 27648 1024 = cubicWord27648 :=
  interval27648_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
