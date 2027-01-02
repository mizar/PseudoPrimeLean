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

/-! # Packed cubic spline interval beginning at 53248 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 53249. -/
private def word53248 : ℕ :=
  eval% refinedCubicLoopPiece 53248 128 415

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53248 : refinedPackInterval 53248 128 = word53248 := by
  rw [refined_cubic_interval_eq (piece := 415) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53377. -/
private def word53376 : ℕ :=
  eval% refinedCubicLoopPiece 53376 128 416

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53376 : refinedPackInterval 53376 128 = word53376 := by
  rw [refined_cubic_interval_eq (piece := 416) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53505. -/
private def word53504 : ℕ :=
  eval% refinedCubicLoopPiece 53504 128 417

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53504 : refinedPackInterval 53504 128 = word53504 := by
  rw [refined_cubic_interval_eq (piece := 417) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53633. -/
private def word53632 : ℕ :=
  eval% refinedCubicLoopPiece 53632 128 418

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53632 : refinedPackInterval 53632 128 = word53632 := by
  rw [refined_cubic_interval_eq (piece := 418) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53761. -/
private def word53760 : ℕ :=
  eval% refinedCubicLoopPiece 53760 128 419

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53760 : refinedPackInterval 53760 128 = word53760 := by
  rw [refined_cubic_interval_eq (piece := 419) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53889. -/
private def word53888 : ℕ :=
  eval% refinedCubicLoopPiece 53888 128 420

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53888 : refinedPackInterval 53888 128 = word53888 := by
  rw [refined_cubic_interval_eq (piece := 420) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54017. -/
private def word54016 : ℕ :=
  eval% refinedCubicLoopPiece 54016 128 421

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54016 : refinedPackInterval 54016 128 = word54016 := by
  rw [refined_cubic_interval_eq (piece := 421) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54145. -/
private def word54144 : ℕ :=
  eval% refinedCubicLoopPiece 54144 128 422

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54144 : refinedPackInterval 54144 128 = word54144 := by
  rw [refined_cubic_interval_eq (piece := 422) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word53248_256 : ℕ :=
  word53248 + (2 ^ 128) ^ 128 * word53376

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53248_256 : refinedPackInterval 53248 256 = word53248_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval53248,
    show 53248 + 128 = 53376 from rfl, interval53376, word53248_256]

/-- Pack consecutive certified intervals in one word. -/
private def word53504_256 : ℕ :=
  word53504 + (2 ^ 128) ^ 128 * word53632

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53504_256 : refinedPackInterval 53504 256 = word53504_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval53504,
    show 53504 + 128 = 53632 from rfl, interval53632, word53504_256]

/-- Pack consecutive certified intervals in one word. -/
private def word53248_512 : ℕ :=
  word53248_256 + (2 ^ 128) ^ 256 * word53504_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53248_512 : refinedPackInterval 53248 512 = word53248_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval53248_256,
    show 53248 + 256 = 53504 from rfl, interval53504_256, word53248_512]

/-- Pack consecutive certified intervals in one word. -/
private def word53760_256 : ℕ :=
  word53760 + (2 ^ 128) ^ 128 * word53888

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53760_256 : refinedPackInterval 53760 256 = word53760_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval53760,
    show 53760 + 128 = 53888 from rfl, interval53888, word53760_256]

/-- Pack consecutive certified intervals in one word. -/
private def word54016_256 : ℕ :=
  word54016 + (2 ^ 128) ^ 128 * word54144

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54016_256 : refinedPackInterval 54016 256 = word54016_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval54016,
    show 54016 + 128 = 54144 from rfl, interval54144, word54016_256]

/-- Pack consecutive certified intervals in one word. -/
private def word53760_512 : ℕ :=
  word53760_256 + (2 ^ 128) ^ 256 * word54016_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53760_512 : refinedPackInterval 53760 512 = word53760_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval53760_256,
    show 53760 + 256 = 54016 from rfl, interval54016_256, word53760_512]

/-- Pack consecutive certified intervals in one word. -/
private def word53248_1024 : ℕ :=
  word53248_512 + (2 ^ 128) ^ 512 * word53760_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval53248_1024 : refinedPackInterval 53248 1024 = word53248_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval53248_512,
    show 53248 + 512 = 53760 from rfl, interval53760_512, word53248_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord53248 : ℕ :=
  word53248_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_53248 : refinedPackInterval 53248 1024 = cubicWord53248 :=
  interval53248_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
