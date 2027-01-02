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

/-! # Packed cubic spline interval beginning at 63488 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 63489. -/
private def word63488 : ℕ :=
  eval% refinedCubicLoopPiece 63488 128 495

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63488 : refinedPackInterval 63488 128 = word63488 := by
  rw [refined_cubic_interval_eq (piece := 495) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63617. -/
private def word63616 : ℕ :=
  eval% refinedCubicLoopPiece 63616 128 496

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63616 : refinedPackInterval 63616 128 = word63616 := by
  rw [refined_cubic_interval_eq (piece := 496) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63745. -/
private def word63744 : ℕ :=
  eval% refinedCubicLoopPiece 63744 128 497

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63744 : refinedPackInterval 63744 128 = word63744 := by
  rw [refined_cubic_interval_eq (piece := 497) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63873. -/
private def word63872 : ℕ :=
  eval% refinedCubicLoopPiece 63872 128 498

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63872 : refinedPackInterval 63872 128 = word63872 := by
  rw [refined_cubic_interval_eq (piece := 498) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64001. -/
private def word64000 : ℕ :=
  eval% refinedCubicLoopPiece 64000 128 499

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64000 : refinedPackInterval 64000 128 = word64000 := by
  rw [refined_cubic_interval_eq (piece := 499) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64129. -/
private def word64128 : ℕ :=
  eval% refinedCubicLoopPiece 64128 128 500

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64128 : refinedPackInterval 64128 128 = word64128 := by
  rw [refined_cubic_interval_eq (piece := 500) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64257. -/
private def word64256 : ℕ :=
  eval% refinedCubicLoopPiece 64256 128 501

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64256 : refinedPackInterval 64256 128 = word64256 := by
  rw [refined_cubic_interval_eq (piece := 501) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64385. -/
private def word64384 : ℕ :=
  eval% refinedCubicLoopPiece 64384 128 502

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64384 : refinedPackInterval 64384 128 = word64384 := by
  rw [refined_cubic_interval_eq (piece := 502) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word63488_256 : ℕ :=
  word63488 + (2 ^ 128) ^ 128 * word63616

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval63488_256 : refinedPackInterval 63488 256 = word63488_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval63488,
    show 63488 + 128 = 63616 from rfl, interval63616, word63488_256]

/-- Pack consecutive certified intervals in one word. -/
private def word63744_256 : ℕ :=
  word63744 + (2 ^ 128) ^ 128 * word63872

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval63744_256 : refinedPackInterval 63744 256 = word63744_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval63744,
    show 63744 + 128 = 63872 from rfl, interval63872, word63744_256]

/-- Pack consecutive certified intervals in one word. -/
private def word63488_512 : ℕ :=
  word63488_256 + (2 ^ 128) ^ 256 * word63744_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval63488_512 : refinedPackInterval 63488 512 = word63488_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval63488_256,
    show 63488 + 256 = 63744 from rfl, interval63744_256, word63488_512]

/-- Pack consecutive certified intervals in one word. -/
private def word64000_256 : ℕ :=
  word64000 + (2 ^ 128) ^ 128 * word64128

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64000_256 : refinedPackInterval 64000 256 = word64000_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval64000,
    show 64000 + 128 = 64128 from rfl, interval64128, word64000_256]

/-- Pack consecutive certified intervals in one word. -/
private def word64256_256 : ℕ :=
  word64256 + (2 ^ 128) ^ 128 * word64384

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64256_256 : refinedPackInterval 64256 256 = word64256_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval64256,
    show 64256 + 128 = 64384 from rfl, interval64384, word64256_256]

/-- Pack consecutive certified intervals in one word. -/
private def word64000_512 : ℕ :=
  word64000_256 + (2 ^ 128) ^ 256 * word64256_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64000_512 : refinedPackInterval 64000 512 = word64000_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval64000_256,
    show 64000 + 256 = 64256 from rfl, interval64256_256, word64000_512]

/-- Pack consecutive certified intervals in one word. -/
private def word63488_1024 : ℕ :=
  word63488_512 + (2 ^ 128) ^ 512 * word64000_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval63488_1024 : refinedPackInterval 63488 1024 = word63488_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval63488_512,
    show 63488 + 512 = 64000 from rfl, interval64000_512, word63488_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord63488 : ℕ :=
  word63488_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_63488 : refinedPackInterval 63488 1024 = cubicWord63488 :=
  interval63488_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
