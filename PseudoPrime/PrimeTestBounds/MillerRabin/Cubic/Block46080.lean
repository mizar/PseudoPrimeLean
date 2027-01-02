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

/-! # Packed cubic spline interval beginning at 46080 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 46081. -/
private def word46080 : ℕ :=
  eval% refinedCubicLoopPiece 46080 128 359

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46080 : refinedPackInterval 46080 128 = word46080 := by
  rw [refined_cubic_interval_eq (piece := 359) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46209. -/
private def word46208 : ℕ :=
  eval% refinedCubicLoopPiece 46208 128 360

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46208 : refinedPackInterval 46208 128 = word46208 := by
  rw [refined_cubic_interval_eq (piece := 360) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46337. -/
private def word46336 : ℕ :=
  eval% refinedCubicLoopPiece 46336 128 361

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46336 : refinedPackInterval 46336 128 = word46336 := by
  rw [refined_cubic_interval_eq (piece := 361) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46465. -/
private def word46464 : ℕ :=
  eval% refinedCubicLoopPiece 46464 128 362

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46464 : refinedPackInterval 46464 128 = word46464 := by
  rw [refined_cubic_interval_eq (piece := 362) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46593. -/
private def word46592 : ℕ :=
  eval% refinedCubicLoopPiece 46592 128 363

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46592 : refinedPackInterval 46592 128 = word46592 := by
  rw [refined_cubic_interval_eq (piece := 363) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46721. -/
private def word46720 : ℕ :=
  eval% refinedCubicLoopPiece 46720 128 364

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46720 : refinedPackInterval 46720 128 = word46720 := by
  rw [refined_cubic_interval_eq (piece := 364) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46849. -/
private def word46848 : ℕ :=
  eval% refinedCubicLoopPiece 46848 128 365

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46848 : refinedPackInterval 46848 128 = word46848 := by
  rw [refined_cubic_interval_eq (piece := 365) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 46977. -/
private def word46976 : ℕ :=
  eval% refinedCubicLoopPiece 46976 128 366

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval46976 : refinedPackInterval 46976 128 = word46976 := by
  rw [refined_cubic_interval_eq (piece := 366) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word46080_256 : ℕ :=
  word46080 + (2 ^ 128) ^ 128 * word46208

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46080_256 : refinedPackInterval 46080 256 = word46080_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval46080,
    show 46080 + 128 = 46208 from rfl, interval46208, word46080_256]

/-- Pack consecutive certified intervals in one word. -/
private def word46336_256 : ℕ :=
  word46336 + (2 ^ 128) ^ 128 * word46464

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46336_256 : refinedPackInterval 46336 256 = word46336_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval46336,
    show 46336 + 128 = 46464 from rfl, interval46464, word46336_256]

/-- Pack consecutive certified intervals in one word. -/
private def word46080_512 : ℕ :=
  word46080_256 + (2 ^ 128) ^ 256 * word46336_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46080_512 : refinedPackInterval 46080 512 = word46080_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval46080_256,
    show 46080 + 256 = 46336 from rfl, interval46336_256, word46080_512]

/-- Pack consecutive certified intervals in one word. -/
private def word46592_256 : ℕ :=
  word46592 + (2 ^ 128) ^ 128 * word46720

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46592_256 : refinedPackInterval 46592 256 = word46592_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval46592,
    show 46592 + 128 = 46720 from rfl, interval46720, word46592_256]

/-- Pack consecutive certified intervals in one word. -/
private def word46848_256 : ℕ :=
  word46848 + (2 ^ 128) ^ 128 * word46976

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46848_256 : refinedPackInterval 46848 256 = word46848_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval46848,
    show 46848 + 128 = 46976 from rfl, interval46976, word46848_256]

/-- Pack consecutive certified intervals in one word. -/
private def word46592_512 : ℕ :=
  word46592_256 + (2 ^ 128) ^ 256 * word46848_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46592_512 : refinedPackInterval 46592 512 = word46592_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval46592_256,
    show 46592 + 256 = 46848 from rfl, interval46848_256, word46592_512]

/-- Pack consecutive certified intervals in one word. -/
private def word46080_1024 : ℕ :=
  word46080_512 + (2 ^ 128) ^ 512 * word46592_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval46080_1024 : refinedPackInterval 46080 1024 = word46080_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval46080_512,
    show 46080 + 512 = 46592 from rfl, interval46592_512, word46080_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord46080 : ℕ :=
  word46080_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_46080 : refinedPackInterval 46080 1024 = cubicWord46080 :=
  interval46080_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
