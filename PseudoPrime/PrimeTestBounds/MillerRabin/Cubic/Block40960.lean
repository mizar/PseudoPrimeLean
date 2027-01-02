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

/-! # Packed cubic spline interval beginning at 40960 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 40961. -/
private def word40960 : ℕ :=
  eval% refinedCubicLoopPiece 40960 128 319

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40960 : refinedPackInterval 40960 128 = word40960 := by
  rw [refined_cubic_interval_eq (piece := 319) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41089. -/
private def word41088 : ℕ :=
  eval% refinedCubicLoopPiece 41088 128 320

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41088 : refinedPackInterval 41088 128 = word41088 := by
  rw [refined_cubic_interval_eq (piece := 320) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41217. -/
private def word41216 : ℕ :=
  eval% refinedCubicLoopPiece 41216 128 321

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41216 : refinedPackInterval 41216 128 = word41216 := by
  rw [refined_cubic_interval_eq (piece := 321) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41345. -/
private def word41344 : ℕ :=
  eval% refinedCubicLoopPiece 41344 128 322

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41344 : refinedPackInterval 41344 128 = word41344 := by
  rw [refined_cubic_interval_eq (piece := 322) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41473. -/
private def word41472 : ℕ :=
  eval% refinedCubicLoopPiece 41472 128 323

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41472 : refinedPackInterval 41472 128 = word41472 := by
  rw [refined_cubic_interval_eq (piece := 323) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41601. -/
private def word41600 : ℕ :=
  eval% refinedCubicLoopPiece 41600 128 324

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41600 : refinedPackInterval 41600 128 = word41600 := by
  rw [refined_cubic_interval_eq (piece := 324) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41729. -/
private def word41728 : ℕ :=
  eval% refinedCubicLoopPiece 41728 128 325

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41728 : refinedPackInterval 41728 128 = word41728 := by
  rw [refined_cubic_interval_eq (piece := 325) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 41857. -/
private def word41856 : ℕ :=
  eval% refinedCubicLoopPiece 41856 128 326

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41856 : refinedPackInterval 41856 128 = word41856 := by
  rw [refined_cubic_interval_eq (piece := 326) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word40960_256 : ℕ :=
  word40960 + (2 ^ 128) ^ 128 * word41088

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40960_256 : refinedPackInterval 40960 256 = word40960_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval40960,
    show 40960 + 128 = 41088 from rfl, interval41088, word40960_256]

/-- Pack consecutive certified intervals in one word. -/
private def word41216_256 : ℕ :=
  word41216 + (2 ^ 128) ^ 128 * word41344

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41216_256 : refinedPackInterval 41216 256 = word41216_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval41216,
    show 41216 + 128 = 41344 from rfl, interval41344, word41216_256]

/-- Pack consecutive certified intervals in one word. -/
private def word40960_512 : ℕ :=
  word40960_256 + (2 ^ 128) ^ 256 * word41216_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40960_512 : refinedPackInterval 40960 512 = word40960_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval40960_256,
    show 40960 + 256 = 41216 from rfl, interval41216_256, word40960_512]

/-- Pack consecutive certified intervals in one word. -/
private def word41472_256 : ℕ :=
  word41472 + (2 ^ 128) ^ 128 * word41600

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41472_256 : refinedPackInterval 41472 256 = word41472_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval41472,
    show 41472 + 128 = 41600 from rfl, interval41600, word41472_256]

/-- Pack consecutive certified intervals in one word. -/
private def word41728_256 : ℕ :=
  word41728 + (2 ^ 128) ^ 128 * word41856

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41728_256 : refinedPackInterval 41728 256 = word41728_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval41728,
    show 41728 + 128 = 41856 from rfl, interval41856, word41728_256]

/-- Pack consecutive certified intervals in one word. -/
private def word41472_512 : ℕ :=
  word41472_256 + (2 ^ 128) ^ 256 * word41728_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41472_512 : refinedPackInterval 41472 512 = word41472_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval41472_256,
    show 41472 + 256 = 41728 from rfl, interval41728_256, word41472_512]

/-- Pack consecutive certified intervals in one word. -/
private def word40960_1024 : ℕ :=
  word40960_512 + (2 ^ 128) ^ 512 * word41472_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40960_1024 : refinedPackInterval 40960 1024 = word40960_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval40960_512,
    show 40960 + 512 = 41472 from rfl, interval41472_512, word40960_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord40960 : ℕ :=
  word40960_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_40960 : refinedPackInterval 40960 1024 = cubicWord40960 :=
  interval40960_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
