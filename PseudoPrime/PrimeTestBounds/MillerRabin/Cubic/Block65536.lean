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

/-! # Packed cubic spline interval beginning at 65536 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 65537. -/
private def word65536 : ℕ :=
  eval% refinedCubicLoopPiece 65536 128 511

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65536 : refinedPackInterval 65536 128 = word65536 := by
  rw [refined_cubic_interval_eq (piece := 511) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65665. -/
private def word65664 : ℕ :=
  eval% refinedCubicLoopPiece 65664 128 512

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65664 : refinedPackInterval 65664 128 = word65664 := by
  rw [refined_cubic_interval_eq (piece := 512) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65793. -/
private def word65792 : ℕ :=
  eval% refinedCubicLoopPiece 65792 128 513

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65792 : refinedPackInterval 65792 128 = word65792 := by
  rw [refined_cubic_interval_eq (piece := 513) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65921. -/
private def word65920 : ℕ :=
  eval% refinedCubicLoopPiece 65920 128 514

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65920 : refinedPackInterval 65920 128 = word65920 := by
  rw [refined_cubic_interval_eq (piece := 514) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 66049. -/
private def word66048 : ℕ :=
  eval% refinedCubicLoopPiece 66048 128 515

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval66048 : refinedPackInterval 66048 128 = word66048 := by
  rw [refined_cubic_interval_eq (piece := 515) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 66177. -/
private def word66176 : ℕ :=
  eval% refinedCubicLoopPiece 66176 128 516

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval66176 : refinedPackInterval 66176 128 = word66176 := by
  rw [refined_cubic_interval_eq (piece := 516) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 66305. -/
private def word66304 : ℕ :=
  eval% refinedCubicLoopPiece 66304 128 517

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval66304 : refinedPackInterval 66304 128 = word66304 := by
  rw [refined_cubic_interval_eq (piece := 517) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 66433. -/
private def word66432 : ℕ :=
  eval% refinedCubicLoopPiece 66432 128 517

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval66432 : refinedPackInterval 66432 128 = word66432 := by
  rw [refined_cubic_interval_eq (piece := 517) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word65536_256 : ℕ :=
  word65536 + (2 ^ 128) ^ 128 * word65664

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65536_256 : refinedPackInterval 65536 256 = word65536_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval65536,
    show 65536 + 128 = 65664 from rfl, interval65664, word65536_256]

/-- Pack consecutive certified intervals in one word. -/
private def word65792_256 : ℕ :=
  word65792 + (2 ^ 128) ^ 128 * word65920

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65792_256 : refinedPackInterval 65792 256 = word65792_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval65792,
    show 65792 + 128 = 65920 from rfl, interval65920, word65792_256]

/-- Pack consecutive certified intervals in one word. -/
private def word65536_512 : ℕ :=
  word65536_256 + (2 ^ 128) ^ 256 * word65792_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65536_512 : refinedPackInterval 65536 512 = word65536_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval65536_256,
    show 65536 + 256 = 65792 from rfl, interval65792_256, word65536_512]

/-- Pack consecutive certified intervals in one word. -/
private def word66048_256 : ℕ :=
  word66048 + (2 ^ 128) ^ 128 * word66176

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval66048_256 : refinedPackInterval 66048 256 = word66048_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval66048,
    show 66048 + 128 = 66176 from rfl, interval66176, word66048_256]

/-- Pack consecutive certified intervals in one word. -/
private def word66304_256 : ℕ :=
  word66304 + (2 ^ 128) ^ 128 * word66432

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval66304_256 : refinedPackInterval 66304 256 = word66304_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval66304,
    show 66304 + 128 = 66432 from rfl, interval66432, word66304_256]

/-- Pack consecutive certified intervals in one word. -/
private def word66048_512 : ℕ :=
  word66048_256 + (2 ^ 128) ^ 256 * word66304_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval66048_512 : refinedPackInterval 66048 512 = word66048_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval66048_256,
    show 66048 + 256 = 66304 from rfl, interval66304_256, word66048_512]

/-- Pack consecutive certified intervals in one word. -/
private def word65536_1024 : ℕ :=
  word65536_512 + (2 ^ 128) ^ 512 * word66048_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65536_1024 : refinedPackInterval 65536 1024 = word65536_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval65536_512,
    show 65536 + 512 = 66048 from rfl, interval66048_512, word65536_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord65536 : ℕ :=
  word65536_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_65536 : refinedPackInterval 65536 1024 = cubicWord65536 :=
  interval65536_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
