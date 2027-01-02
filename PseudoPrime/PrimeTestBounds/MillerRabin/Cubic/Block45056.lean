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

/-! # Packed cubic spline interval beginning at 45056 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 45057. -/
private def word45056 : ℕ :=
  eval% refinedCubicLoopPiece 45056 128 351

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45056 : refinedPackInterval 45056 128 = word45056 := by
  rw [refined_cubic_interval_eq (piece := 351) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45185. -/
private def word45184 : ℕ :=
  eval% refinedCubicLoopPiece 45184 128 352

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45184 : refinedPackInterval 45184 128 = word45184 := by
  rw [refined_cubic_interval_eq (piece := 352) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45313. -/
private def word45312 : ℕ :=
  eval% refinedCubicLoopPiece 45312 128 353

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45312 : refinedPackInterval 45312 128 = word45312 := by
  rw [refined_cubic_interval_eq (piece := 353) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45441. -/
private def word45440 : ℕ :=
  eval% refinedCubicLoopPiece 45440 128 354

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45440 : refinedPackInterval 45440 128 = word45440 := by
  rw [refined_cubic_interval_eq (piece := 354) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45569. -/
private def word45568 : ℕ :=
  eval% refinedCubicLoopPiece 45568 128 355

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45568 : refinedPackInterval 45568 128 = word45568 := by
  rw [refined_cubic_interval_eq (piece := 355) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45697. -/
private def word45696 : ℕ :=
  eval% refinedCubicLoopPiece 45696 128 356

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45696 : refinedPackInterval 45696 128 = word45696 := by
  rw [refined_cubic_interval_eq (piece := 356) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45825. -/
private def word45824 : ℕ :=
  eval% refinedCubicLoopPiece 45824 128 357

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45824 : refinedPackInterval 45824 128 = word45824 := by
  rw [refined_cubic_interval_eq (piece := 357) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 45953. -/
private def word45952 : ℕ :=
  eval% refinedCubicLoopPiece 45952 128 358

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval45952 : refinedPackInterval 45952 128 = word45952 := by
  rw [refined_cubic_interval_eq (piece := 358) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word45056_256 : ℕ :=
  word45056 + (2 ^ 128) ^ 128 * word45184

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45056_256 : refinedPackInterval 45056 256 = word45056_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval45056,
    show 45056 + 128 = 45184 from rfl, interval45184, word45056_256]

/-- Pack consecutive certified intervals in one word. -/
private def word45312_256 : ℕ :=
  word45312 + (2 ^ 128) ^ 128 * word45440

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45312_256 : refinedPackInterval 45312 256 = word45312_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval45312,
    show 45312 + 128 = 45440 from rfl, interval45440, word45312_256]

/-- Pack consecutive certified intervals in one word. -/
private def word45056_512 : ℕ :=
  word45056_256 + (2 ^ 128) ^ 256 * word45312_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45056_512 : refinedPackInterval 45056 512 = word45056_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval45056_256,
    show 45056 + 256 = 45312 from rfl, interval45312_256, word45056_512]

/-- Pack consecutive certified intervals in one word. -/
private def word45568_256 : ℕ :=
  word45568 + (2 ^ 128) ^ 128 * word45696

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45568_256 : refinedPackInterval 45568 256 = word45568_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval45568,
    show 45568 + 128 = 45696 from rfl, interval45696, word45568_256]

/-- Pack consecutive certified intervals in one word. -/
private def word45824_256 : ℕ :=
  word45824 + (2 ^ 128) ^ 128 * word45952

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45824_256 : refinedPackInterval 45824 256 = word45824_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval45824,
    show 45824 + 128 = 45952 from rfl, interval45952, word45824_256]

/-- Pack consecutive certified intervals in one word. -/
private def word45568_512 : ℕ :=
  word45568_256 + (2 ^ 128) ^ 256 * word45824_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45568_512 : refinedPackInterval 45568 512 = word45568_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval45568_256,
    show 45568 + 256 = 45824 from rfl, interval45824_256, word45568_512]

/-- Pack consecutive certified intervals in one word. -/
private def word45056_1024 : ℕ :=
  word45056_512 + (2 ^ 128) ^ 512 * word45568_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval45056_1024 : refinedPackInterval 45056 1024 = word45056_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval45056_512,
    show 45056 + 512 = 45568 from rfl, interval45568_512, word45056_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord45056 : ℕ :=
  word45056_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_45056 : refinedPackInterval 45056 1024 = cubicWord45056 :=
  interval45056_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
