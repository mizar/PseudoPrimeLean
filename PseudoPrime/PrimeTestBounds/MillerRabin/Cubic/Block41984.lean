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

/-! # Packed cubic spline interval beginning at 41984 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 41985. -/
private def word41984 : ℕ :=
  eval% refinedCubicLoopPiece 41984 128 327

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval41984 : refinedPackInterval 41984 128 = word41984 := by
  rw [refined_cubic_interval_eq (piece := 327) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42113. -/
private def word42112 : ℕ :=
  eval% refinedCubicLoopPiece 42112 128 328

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42112 : refinedPackInterval 42112 128 = word42112 := by
  rw [refined_cubic_interval_eq (piece := 328) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42241. -/
private def word42240 : ℕ :=
  eval% refinedCubicLoopPiece 42240 128 329

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42240 : refinedPackInterval 42240 128 = word42240 := by
  rw [refined_cubic_interval_eq (piece := 329) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42369. -/
private def word42368 : ℕ :=
  eval% refinedCubicLoopPiece 42368 128 330

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42368 : refinedPackInterval 42368 128 = word42368 := by
  rw [refined_cubic_interval_eq (piece := 330) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42497. -/
private def word42496 : ℕ :=
  eval% refinedCubicLoopPiece 42496 128 331

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42496 : refinedPackInterval 42496 128 = word42496 := by
  rw [refined_cubic_interval_eq (piece := 331) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42625. -/
private def word42624 : ℕ :=
  eval% refinedCubicLoopPiece 42624 128 332

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42624 : refinedPackInterval 42624 128 = word42624 := by
  rw [refined_cubic_interval_eq (piece := 332) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42753. -/
private def word42752 : ℕ :=
  eval% refinedCubicLoopPiece 42752 128 333

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42752 : refinedPackInterval 42752 128 = word42752 := by
  rw [refined_cubic_interval_eq (piece := 333) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 42881. -/
private def word42880 : ℕ :=
  eval% refinedCubicLoopPiece 42880 128 334

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval42880 : refinedPackInterval 42880 128 = word42880 := by
  rw [refined_cubic_interval_eq (piece := 334) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word41984_256 : ℕ :=
  word41984 + (2 ^ 128) ^ 128 * word42112

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41984_256 : refinedPackInterval 41984 256 = word41984_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval41984,
    show 41984 + 128 = 42112 from rfl, interval42112, word41984_256]

/-- Pack consecutive certified intervals in one word. -/
private def word42240_256 : ℕ :=
  word42240 + (2 ^ 128) ^ 128 * word42368

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval42240_256 : refinedPackInterval 42240 256 = word42240_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval42240,
    show 42240 + 128 = 42368 from rfl, interval42368, word42240_256]

/-- Pack consecutive certified intervals in one word. -/
private def word41984_512 : ℕ :=
  word41984_256 + (2 ^ 128) ^ 256 * word42240_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41984_512 : refinedPackInterval 41984 512 = word41984_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval41984_256,
    show 41984 + 256 = 42240 from rfl, interval42240_256, word41984_512]

/-- Pack consecutive certified intervals in one word. -/
private def word42496_256 : ℕ :=
  word42496 + (2 ^ 128) ^ 128 * word42624

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval42496_256 : refinedPackInterval 42496 256 = word42496_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval42496,
    show 42496 + 128 = 42624 from rfl, interval42624, word42496_256]

/-- Pack consecutive certified intervals in one word. -/
private def word42752_256 : ℕ :=
  word42752 + (2 ^ 128) ^ 128 * word42880

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval42752_256 : refinedPackInterval 42752 256 = word42752_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval42752,
    show 42752 + 128 = 42880 from rfl, interval42880, word42752_256]

/-- Pack consecutive certified intervals in one word. -/
private def word42496_512 : ℕ :=
  word42496_256 + (2 ^ 128) ^ 256 * word42752_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval42496_512 : refinedPackInterval 42496 512 = word42496_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval42496_256,
    show 42496 + 256 = 42752 from rfl, interval42752_256, word42496_512]

/-- Pack consecutive certified intervals in one word. -/
private def word41984_1024 : ℕ :=
  word41984_512 + (2 ^ 128) ^ 512 * word42496_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval41984_1024 : refinedPackInterval 41984 1024 = word41984_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval41984_512,
    show 41984 + 512 = 42496 from rfl, interval42496_512, word41984_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord41984 : ℕ :=
  word41984_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_41984 : refinedPackInterval 41984 1024 = cubicWord41984 :=
  interval41984_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
