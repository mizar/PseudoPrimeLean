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

/-! # Packed cubic spline interval beginning at 55296 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 55297. -/
private def word55296 : ℕ :=
  eval% refinedCubicLoopPiece 55296 128 431

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55296 : refinedPackInterval 55296 128 = word55296 := by
  rw [refined_cubic_interval_eq (piece := 431) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55425. -/
private def word55424 : ℕ :=
  eval% refinedCubicLoopPiece 55424 128 432

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55424 : refinedPackInterval 55424 128 = word55424 := by
  rw [refined_cubic_interval_eq (piece := 432) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55553. -/
private def word55552 : ℕ :=
  eval% refinedCubicLoopPiece 55552 128 433

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55552 : refinedPackInterval 55552 128 = word55552 := by
  rw [refined_cubic_interval_eq (piece := 433) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55681. -/
private def word55680 : ℕ :=
  eval% refinedCubicLoopPiece 55680 128 434

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55680 : refinedPackInterval 55680 128 = word55680 := by
  rw [refined_cubic_interval_eq (piece := 434) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55809. -/
private def word55808 : ℕ :=
  eval% refinedCubicLoopPiece 55808 128 435

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55808 : refinedPackInterval 55808 128 = word55808 := by
  rw [refined_cubic_interval_eq (piece := 435) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55937. -/
private def word55936 : ℕ :=
  eval% refinedCubicLoopPiece 55936 128 436

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55936 : refinedPackInterval 55936 128 = word55936 := by
  rw [refined_cubic_interval_eq (piece := 436) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56065. -/
private def word56064 : ℕ :=
  eval% refinedCubicLoopPiece 56064 128 437

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56064 : refinedPackInterval 56064 128 = word56064 := by
  rw [refined_cubic_interval_eq (piece := 437) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56193. -/
private def word56192 : ℕ :=
  eval% refinedCubicLoopPiece 56192 128 438

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56192 : refinedPackInterval 56192 128 = word56192 := by
  rw [refined_cubic_interval_eq (piece := 438) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word55296_256 : ℕ :=
  word55296 + (2 ^ 128) ^ 128 * word55424

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55296_256 : refinedPackInterval 55296 256 = word55296_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval55296,
    show 55296 + 128 = 55424 from rfl, interval55424, word55296_256]

/-- Pack consecutive certified intervals in one word. -/
private def word55552_256 : ℕ :=
  word55552 + (2 ^ 128) ^ 128 * word55680

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55552_256 : refinedPackInterval 55552 256 = word55552_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval55552,
    show 55552 + 128 = 55680 from rfl, interval55680, word55552_256]

/-- Pack consecutive certified intervals in one word. -/
private def word55296_512 : ℕ :=
  word55296_256 + (2 ^ 128) ^ 256 * word55552_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55296_512 : refinedPackInterval 55296 512 = word55296_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval55296_256,
    show 55296 + 256 = 55552 from rfl, interval55552_256, word55296_512]

/-- Pack consecutive certified intervals in one word. -/
private def word55808_256 : ℕ :=
  word55808 + (2 ^ 128) ^ 128 * word55936

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55808_256 : refinedPackInterval 55808 256 = word55808_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval55808,
    show 55808 + 128 = 55936 from rfl, interval55936, word55808_256]

/-- Pack consecutive certified intervals in one word. -/
private def word56064_256 : ℕ :=
  word56064 + (2 ^ 128) ^ 128 * word56192

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56064_256 : refinedPackInterval 56064 256 = word56064_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval56064,
    show 56064 + 128 = 56192 from rfl, interval56192, word56064_256]

/-- Pack consecutive certified intervals in one word. -/
private def word55808_512 : ℕ :=
  word55808_256 + (2 ^ 128) ^ 256 * word56064_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55808_512 : refinedPackInterval 55808 512 = word55808_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval55808_256,
    show 55808 + 256 = 56064 from rfl, interval56064_256, word55808_512]

/-- Pack consecutive certified intervals in one word. -/
private def word55296_1024 : ℕ :=
  word55296_512 + (2 ^ 128) ^ 512 * word55808_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55296_1024 : refinedPackInterval 55296 1024 = word55296_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval55296_512,
    show 55296 + 512 = 55808 from rfl, interval55808_512, word55296_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord55296 : ℕ :=
  word55296_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_55296 : refinedPackInterval 55296 1024 = cubicWord55296 :=
  interval55296_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
