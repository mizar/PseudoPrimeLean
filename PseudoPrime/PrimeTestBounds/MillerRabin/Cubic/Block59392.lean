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

/-! # Packed cubic spline interval beginning at 59392 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 59393. -/
private def word59392 : ℕ :=
  eval% refinedCubicLoopPiece 59392 128 463

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59392 : refinedPackInterval 59392 128 = word59392 := by
  rw [refined_cubic_interval_eq (piece := 463) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59521. -/
private def word59520 : ℕ :=
  eval% refinedCubicLoopPiece 59520 128 464

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59520 : refinedPackInterval 59520 128 = word59520 := by
  rw [refined_cubic_interval_eq (piece := 464) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59649. -/
private def word59648 : ℕ :=
  eval% refinedCubicLoopPiece 59648 128 465

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59648 : refinedPackInterval 59648 128 = word59648 := by
  rw [refined_cubic_interval_eq (piece := 465) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59777. -/
private def word59776 : ℕ :=
  eval% refinedCubicLoopPiece 59776 128 466

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59776 : refinedPackInterval 59776 128 = word59776 := by
  rw [refined_cubic_interval_eq (piece := 466) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 59905. -/
private def word59904 : ℕ :=
  eval% refinedCubicLoopPiece 59904 128 467

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval59904 : refinedPackInterval 59904 128 = word59904 := by
  rw [refined_cubic_interval_eq (piece := 467) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60033. -/
private def word60032 : ℕ :=
  eval% refinedCubicLoopPiece 60032 128 468

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60032 : refinedPackInterval 60032 128 = word60032 := by
  rw [refined_cubic_interval_eq (piece := 468) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60161. -/
private def word60160 : ℕ :=
  eval% refinedCubicLoopPiece 60160 128 469

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60160 : refinedPackInterval 60160 128 = word60160 := by
  rw [refined_cubic_interval_eq (piece := 469) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60289. -/
private def word60288 : ℕ :=
  eval% refinedCubicLoopPiece 60288 128 470

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60288 : refinedPackInterval 60288 128 = word60288 := by
  rw [refined_cubic_interval_eq (piece := 470) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word59392_256 : ℕ :=
  word59392 + (2 ^ 128) ^ 128 * word59520

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59392_256 : refinedPackInterval 59392 256 = word59392_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval59392,
    show 59392 + 128 = 59520 from rfl, interval59520, word59392_256]

/-- Pack consecutive certified intervals in one word. -/
private def word59648_256 : ℕ :=
  word59648 + (2 ^ 128) ^ 128 * word59776

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59648_256 : refinedPackInterval 59648 256 = word59648_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval59648,
    show 59648 + 128 = 59776 from rfl, interval59776, word59648_256]

/-- Pack consecutive certified intervals in one word. -/
private def word59392_512 : ℕ :=
  word59392_256 + (2 ^ 128) ^ 256 * word59648_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59392_512 : refinedPackInterval 59392 512 = word59392_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval59392_256,
    show 59392 + 256 = 59648 from rfl, interval59648_256, word59392_512]

/-- Pack consecutive certified intervals in one word. -/
private def word59904_256 : ℕ :=
  word59904 + (2 ^ 128) ^ 128 * word60032

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59904_256 : refinedPackInterval 59904 256 = word59904_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval59904,
    show 59904 + 128 = 60032 from rfl, interval60032, word59904_256]

/-- Pack consecutive certified intervals in one word. -/
private def word60160_256 : ℕ :=
  word60160 + (2 ^ 128) ^ 128 * word60288

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60160_256 : refinedPackInterval 60160 256 = word60160_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval60160,
    show 60160 + 128 = 60288 from rfl, interval60288, word60160_256]

/-- Pack consecutive certified intervals in one word. -/
private def word59904_512 : ℕ :=
  word59904_256 + (2 ^ 128) ^ 256 * word60160_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59904_512 : refinedPackInterval 59904 512 = word59904_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval59904_256,
    show 59904 + 256 = 60160 from rfl, interval60160_256, word59904_512]

/-- Pack consecutive certified intervals in one word. -/
private def word59392_1024 : ℕ :=
  word59392_512 + (2 ^ 128) ^ 512 * word59904_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval59392_1024 : refinedPackInterval 59392 1024 = word59392_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval59392_512,
    show 59392 + 512 = 59904 from rfl, interval59904_512, word59392_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord59392 : ℕ :=
  word59392_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_59392 : refinedPackInterval 59392 1024 = cubicWord59392 :=
  interval59392_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
