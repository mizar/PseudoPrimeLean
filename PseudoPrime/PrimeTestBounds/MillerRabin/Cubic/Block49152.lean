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

/-! # Packed cubic spline interval beginning at 49152 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 49153. -/
private def word49152 : ℕ :=
  eval% refinedCubicLoopPiece 49152 128 383

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49152 : refinedPackInterval 49152 128 = word49152 := by
  rw [refined_cubic_interval_eq (piece := 383) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49281. -/
private def word49280 : ℕ :=
  eval% refinedCubicLoopPiece 49280 128 384

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49280 : refinedPackInterval 49280 128 = word49280 := by
  rw [refined_cubic_interval_eq (piece := 384) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49409. -/
private def word49408 : ℕ :=
  eval% refinedCubicLoopPiece 49408 128 385

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49408 : refinedPackInterval 49408 128 = word49408 := by
  rw [refined_cubic_interval_eq (piece := 385) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49537. -/
private def word49536 : ℕ :=
  eval% refinedCubicLoopPiece 49536 128 386

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49536 : refinedPackInterval 49536 128 = word49536 := by
  rw [refined_cubic_interval_eq (piece := 386) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49665. -/
private def word49664 : ℕ :=
  eval% refinedCubicLoopPiece 49664 128 387

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49664 : refinedPackInterval 49664 128 = word49664 := by
  rw [refined_cubic_interval_eq (piece := 387) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49793. -/
private def word49792 : ℕ :=
  eval% refinedCubicLoopPiece 49792 128 388

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49792 : refinedPackInterval 49792 128 = word49792 := by
  rw [refined_cubic_interval_eq (piece := 388) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49921. -/
private def word49920 : ℕ :=
  eval% refinedCubicLoopPiece 49920 128 389

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49920 : refinedPackInterval 49920 128 = word49920 := by
  rw [refined_cubic_interval_eq (piece := 389) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 50049. -/
private def word50048 : ℕ :=
  eval% refinedCubicLoopPiece 50048 128 390

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval50048 : refinedPackInterval 50048 128 = word50048 := by
  rw [refined_cubic_interval_eq (piece := 390) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word49152_256 : ℕ :=
  word49152 + (2 ^ 128) ^ 128 * word49280

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49152_256 : refinedPackInterval 49152 256 = word49152_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval49152,
    show 49152 + 128 = 49280 from rfl, interval49280, word49152_256]

/-- Pack consecutive certified intervals in one word. -/
private def word49408_256 : ℕ :=
  word49408 + (2 ^ 128) ^ 128 * word49536

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49408_256 : refinedPackInterval 49408 256 = word49408_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval49408,
    show 49408 + 128 = 49536 from rfl, interval49536, word49408_256]

/-- Pack consecutive certified intervals in one word. -/
private def word49152_512 : ℕ :=
  word49152_256 + (2 ^ 128) ^ 256 * word49408_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49152_512 : refinedPackInterval 49152 512 = word49152_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval49152_256,
    show 49152 + 256 = 49408 from rfl, interval49408_256, word49152_512]

/-- Pack consecutive certified intervals in one word. -/
private def word49664_256 : ℕ :=
  word49664 + (2 ^ 128) ^ 128 * word49792

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49664_256 : refinedPackInterval 49664 256 = word49664_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval49664,
    show 49664 + 128 = 49792 from rfl, interval49792, word49664_256]

/-- Pack consecutive certified intervals in one word. -/
private def word49920_256 : ℕ :=
  word49920 + (2 ^ 128) ^ 128 * word50048

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49920_256 : refinedPackInterval 49920 256 = word49920_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval49920,
    show 49920 + 128 = 50048 from rfl, interval50048, word49920_256]

/-- Pack consecutive certified intervals in one word. -/
private def word49664_512 : ℕ :=
  word49664_256 + (2 ^ 128) ^ 256 * word49920_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49664_512 : refinedPackInterval 49664 512 = word49664_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval49664_256,
    show 49664 + 256 = 49920 from rfl, interval49920_256, word49664_512]

/-- Pack consecutive certified intervals in one word. -/
private def word49152_1024 : ℕ :=
  word49152_512 + (2 ^ 128) ^ 512 * word49664_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval49152_1024 : refinedPackInterval 49152 1024 = word49152_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval49152_512,
    show 49152 + 512 = 49664 from rfl, interval49664_512, word49152_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord49152 : ℕ :=
  word49152_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_49152 : refinedPackInterval 49152 1024 = cubicWord49152 :=
  interval49152_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
