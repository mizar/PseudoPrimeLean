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

/-! # Packed cubic spline interval beginning at 21504 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 21505. -/
private def word21504 : ℕ :=
  eval% refinedCubicLoopPiece 21504 128 167

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21504 : refinedPackInterval 21504 128 = word21504 := by
  rw [refined_cubic_interval_eq (piece := 167) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21633. -/
private def word21632 : ℕ :=
  eval% refinedCubicLoopPiece 21632 128 168

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21632 : refinedPackInterval 21632 128 = word21632 := by
  rw [refined_cubic_interval_eq (piece := 168) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21761. -/
private def word21760 : ℕ :=
  eval% refinedCubicLoopPiece 21760 128 169

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21760 : refinedPackInterval 21760 128 = word21760 := by
  rw [refined_cubic_interval_eq (piece := 169) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21889. -/
private def word21888 : ℕ :=
  eval% refinedCubicLoopPiece 21888 128 170

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21888 : refinedPackInterval 21888 128 = word21888 := by
  rw [refined_cubic_interval_eq (piece := 170) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22017. -/
private def word22016 : ℕ :=
  eval% refinedCubicLoopPiece 22016 128 171

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22016 : refinedPackInterval 22016 128 = word22016 := by
  rw [refined_cubic_interval_eq (piece := 171) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22145. -/
private def word22144 : ℕ :=
  eval% refinedCubicLoopPiece 22144 128 172

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22144 : refinedPackInterval 22144 128 = word22144 := by
  rw [refined_cubic_interval_eq (piece := 172) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22273. -/
private def word22272 : ℕ :=
  eval% refinedCubicLoopPiece 22272 128 173

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22272 : refinedPackInterval 22272 128 = word22272 := by
  rw [refined_cubic_interval_eq (piece := 173) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 22401. -/
private def word22400 : ℕ :=
  eval% refinedCubicLoopPiece 22400 128 174

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval22400 : refinedPackInterval 22400 128 = word22400 := by
  rw [refined_cubic_interval_eq (piece := 174) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word21504_256 : ℕ :=
  word21504 + (2 ^ 128) ^ 128 * word21632

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval21504_256 : refinedPackInterval 21504 256 = word21504_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval21504,
    show 21504 + 128 = 21632 from rfl, interval21632, word21504_256]

/-- Pack consecutive certified intervals in one word. -/
private def word21760_256 : ℕ :=
  word21760 + (2 ^ 128) ^ 128 * word21888

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval21760_256 : refinedPackInterval 21760 256 = word21760_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval21760,
    show 21760 + 128 = 21888 from rfl, interval21888, word21760_256]

/-- Pack consecutive certified intervals in one word. -/
private def word21504_512 : ℕ :=
  word21504_256 + (2 ^ 128) ^ 256 * word21760_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval21504_512 : refinedPackInterval 21504 512 = word21504_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval21504_256,
    show 21504 + 256 = 21760 from rfl, interval21760_256, word21504_512]

/-- Pack consecutive certified intervals in one word. -/
private def word22016_256 : ℕ :=
  word22016 + (2 ^ 128) ^ 128 * word22144

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22016_256 : refinedPackInterval 22016 256 = word22016_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval22016,
    show 22016 + 128 = 22144 from rfl, interval22144, word22016_256]

/-- Pack consecutive certified intervals in one word. -/
private def word22272_256 : ℕ :=
  word22272 + (2 ^ 128) ^ 128 * word22400

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22272_256 : refinedPackInterval 22272 256 = word22272_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval22272,
    show 22272 + 128 = 22400 from rfl, interval22400, word22272_256]

/-- Pack consecutive certified intervals in one word. -/
private def word22016_512 : ℕ :=
  word22016_256 + (2 ^ 128) ^ 256 * word22272_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval22016_512 : refinedPackInterval 22016 512 = word22016_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval22016_256,
    show 22016 + 256 = 22272 from rfl, interval22272_256, word22016_512]

/-- Pack consecutive certified intervals in one word. -/
private def word21504_1024 : ℕ :=
  word21504_512 + (2 ^ 128) ^ 512 * word22016_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval21504_1024 : refinedPackInterval 21504 1024 = word21504_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval21504_512,
    show 21504 + 512 = 22016 from rfl, interval22016_512, word21504_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord21504 : ℕ :=
  word21504_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_21504 : refinedPackInterval 21504 1024 = cubicWord21504 :=
  interval21504_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
