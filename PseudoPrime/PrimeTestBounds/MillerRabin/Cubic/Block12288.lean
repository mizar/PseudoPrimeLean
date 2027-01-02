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

/-! # Packed cubic spline interval beginning at 12288 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 12289. -/
private def word12288 : ℕ :=
  eval% refinedCubicLoopPiece 12288 128 95

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12288 : refinedPackInterval 12288 128 = word12288 := by
  rw [refined_cubic_interval_eq (piece := 95) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12417. -/
private def word12416 : ℕ :=
  eval% refinedCubicLoopPiece 12416 128 96

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12416 : refinedPackInterval 12416 128 = word12416 := by
  rw [refined_cubic_interval_eq (piece := 96) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12545. -/
private def word12544 : ℕ :=
  eval% refinedCubicLoopPiece 12544 128 97

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12544 : refinedPackInterval 12544 128 = word12544 := by
  rw [refined_cubic_interval_eq (piece := 97) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12673. -/
private def word12672 : ℕ :=
  eval% refinedCubicLoopPiece 12672 128 98

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12672 : refinedPackInterval 12672 128 = word12672 := by
  rw [refined_cubic_interval_eq (piece := 98) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12801. -/
private def word12800 : ℕ :=
  eval% refinedCubicLoopPiece 12800 128 99

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12800 : refinedPackInterval 12800 128 = word12800 := by
  rw [refined_cubic_interval_eq (piece := 99) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12929. -/
private def word12928 : ℕ :=
  eval% refinedCubicLoopPiece 12928 128 100

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12928 : refinedPackInterval 12928 128 = word12928 := by
  rw [refined_cubic_interval_eq (piece := 100) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13057. -/
private def word13056 : ℕ :=
  eval% refinedCubicLoopPiece 13056 128 101

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13056 : refinedPackInterval 13056 128 = word13056 := by
  rw [refined_cubic_interval_eq (piece := 101) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13185. -/
private def word13184 : ℕ :=
  eval% refinedCubicLoopPiece 13184 128 102

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13184 : refinedPackInterval 13184 128 = word13184 := by
  rw [refined_cubic_interval_eq (piece := 102) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word12288_256 : ℕ :=
  word12288 + (2 ^ 128) ^ 128 * word12416

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12288_256 : refinedPackInterval 12288 256 = word12288_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval12288,
    show 12288 + 128 = 12416 from rfl, interval12416, word12288_256]

/-- Pack consecutive certified intervals in one word. -/
private def word12544_256 : ℕ :=
  word12544 + (2 ^ 128) ^ 128 * word12672

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12544_256 : refinedPackInterval 12544 256 = word12544_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval12544,
    show 12544 + 128 = 12672 from rfl, interval12672, word12544_256]

/-- Pack consecutive certified intervals in one word. -/
private def word12288_512 : ℕ :=
  word12288_256 + (2 ^ 128) ^ 256 * word12544_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12288_512 : refinedPackInterval 12288 512 = word12288_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval12288_256,
    show 12288 + 256 = 12544 from rfl, interval12544_256, word12288_512]

/-- Pack consecutive certified intervals in one word. -/
private def word12800_256 : ℕ :=
  word12800 + (2 ^ 128) ^ 128 * word12928

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12800_256 : refinedPackInterval 12800 256 = word12800_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval12800,
    show 12800 + 128 = 12928 from rfl, interval12928, word12800_256]

/-- Pack consecutive certified intervals in one word. -/
private def word13056_256 : ℕ :=
  word13056 + (2 ^ 128) ^ 128 * word13184

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13056_256 : refinedPackInterval 13056 256 = word13056_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval13056,
    show 13056 + 128 = 13184 from rfl, interval13184, word13056_256]

/-- Pack consecutive certified intervals in one word. -/
private def word12800_512 : ℕ :=
  word12800_256 + (2 ^ 128) ^ 256 * word13056_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12800_512 : refinedPackInterval 12800 512 = word12800_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval12800_256,
    show 12800 + 256 = 13056 from rfl, interval13056_256, word12800_512]

/-- Pack consecutive certified intervals in one word. -/
private def word12288_1024 : ℕ :=
  word12288_512 + (2 ^ 128) ^ 512 * word12800_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12288_1024 : refinedPackInterval 12288 1024 = word12288_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval12288_512,
    show 12288 + 512 = 12800 from rfl, interval12800_512, word12288_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord12288 : ℕ :=
  word12288_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_12288 : refinedPackInterval 12288 1024 = cubicWord12288 :=
  interval12288_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
