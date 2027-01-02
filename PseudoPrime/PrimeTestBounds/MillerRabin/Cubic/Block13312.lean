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

/-! # Packed cubic spline interval beginning at 13312 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 13313. -/
private def word13312 : ℕ :=
  eval% refinedCubicLoopPiece 13312 128 103

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13312 : refinedPackInterval 13312 128 = word13312 := by
  rw [refined_cubic_interval_eq (piece := 103) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13441. -/
private def word13440 : ℕ :=
  eval% refinedCubicLoopPiece 13440 128 104

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13440 : refinedPackInterval 13440 128 = word13440 := by
  rw [refined_cubic_interval_eq (piece := 104) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13569. -/
private def word13568 : ℕ :=
  eval% refinedCubicLoopPiece 13568 128 105

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13568 : refinedPackInterval 13568 128 = word13568 := by
  rw [refined_cubic_interval_eq (piece := 105) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13697. -/
private def word13696 : ℕ :=
  eval% refinedCubicLoopPiece 13696 128 106

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13696 : refinedPackInterval 13696 128 = word13696 := by
  rw [refined_cubic_interval_eq (piece := 106) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13825. -/
private def word13824 : ℕ :=
  eval% refinedCubicLoopPiece 13824 128 107

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13824 : refinedPackInterval 13824 128 = word13824 := by
  rw [refined_cubic_interval_eq (piece := 107) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 13953. -/
private def word13952 : ℕ :=
  eval% refinedCubicLoopPiece 13952 128 108

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval13952 : refinedPackInterval 13952 128 = word13952 := by
  rw [refined_cubic_interval_eq (piece := 108) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14081. -/
private def word14080 : ℕ :=
  eval% refinedCubicLoopPiece 14080 128 109

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14080 : refinedPackInterval 14080 128 = word14080 := by
  rw [refined_cubic_interval_eq (piece := 109) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14209. -/
private def word14208 : ℕ :=
  eval% refinedCubicLoopPiece 14208 128 110

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14208 : refinedPackInterval 14208 128 = word14208 := by
  rw [refined_cubic_interval_eq (piece := 110) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word13312_256 : ℕ :=
  word13312 + (2 ^ 128) ^ 128 * word13440

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13312_256 : refinedPackInterval 13312 256 = word13312_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval13312,
    show 13312 + 128 = 13440 from rfl, interval13440, word13312_256]

/-- Pack consecutive certified intervals in one word. -/
private def word13568_256 : ℕ :=
  word13568 + (2 ^ 128) ^ 128 * word13696

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13568_256 : refinedPackInterval 13568 256 = word13568_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval13568,
    show 13568 + 128 = 13696 from rfl, interval13696, word13568_256]

/-- Pack consecutive certified intervals in one word. -/
private def word13312_512 : ℕ :=
  word13312_256 + (2 ^ 128) ^ 256 * word13568_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13312_512 : refinedPackInterval 13312 512 = word13312_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval13312_256,
    show 13312 + 256 = 13568 from rfl, interval13568_256, word13312_512]

/-- Pack consecutive certified intervals in one word. -/
private def word13824_256 : ℕ :=
  word13824 + (2 ^ 128) ^ 128 * word13952

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13824_256 : refinedPackInterval 13824 256 = word13824_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval13824,
    show 13824 + 128 = 13952 from rfl, interval13952, word13824_256]

/-- Pack consecutive certified intervals in one word. -/
private def word14080_256 : ℕ :=
  word14080 + (2 ^ 128) ^ 128 * word14208

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14080_256 : refinedPackInterval 14080 256 = word14080_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval14080,
    show 14080 + 128 = 14208 from rfl, interval14208, word14080_256]

/-- Pack consecutive certified intervals in one word. -/
private def word13824_512 : ℕ :=
  word13824_256 + (2 ^ 128) ^ 256 * word14080_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13824_512 : refinedPackInterval 13824 512 = word13824_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval13824_256,
    show 13824 + 256 = 14080 from rfl, interval14080_256, word13824_512]

/-- Pack consecutive certified intervals in one word. -/
private def word13312_1024 : ℕ :=
  word13312_512 + (2 ^ 128) ^ 512 * word13824_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval13312_1024 : refinedPackInterval 13312 1024 = word13312_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval13312_512,
    show 13312 + 512 = 13824 from rfl, interval13824_512, word13312_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord13312 : ℕ :=
  word13312_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_13312 : refinedPackInterval 13312 1024 = cubicWord13312 :=
  interval13312_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
