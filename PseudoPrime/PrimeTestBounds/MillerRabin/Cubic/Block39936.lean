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

/-! # Packed cubic spline interval beginning at 39936 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 39937. -/
private def word39936 : ℕ :=
  eval% refinedCubicLoopPiece 39936 128 311

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39936 : refinedPackInterval 39936 128 = word39936 := by
  rw [refined_cubic_interval_eq (piece := 311) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40065. -/
private def word40064 : ℕ :=
  eval% refinedCubicLoopPiece 40064 128 312

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40064 : refinedPackInterval 40064 128 = word40064 := by
  rw [refined_cubic_interval_eq (piece := 312) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40193. -/
private def word40192 : ℕ :=
  eval% refinedCubicLoopPiece 40192 128 313

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40192 : refinedPackInterval 40192 128 = word40192 := by
  rw [refined_cubic_interval_eq (piece := 313) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40321. -/
private def word40320 : ℕ :=
  eval% refinedCubicLoopPiece 40320 128 314

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40320 : refinedPackInterval 40320 128 = word40320 := by
  rw [refined_cubic_interval_eq (piece := 314) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40449. -/
private def word40448 : ℕ :=
  eval% refinedCubicLoopPiece 40448 128 315

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40448 : refinedPackInterval 40448 128 = word40448 := by
  rw [refined_cubic_interval_eq (piece := 315) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40577. -/
private def word40576 : ℕ :=
  eval% refinedCubicLoopPiece 40576 128 316

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40576 : refinedPackInterval 40576 128 = word40576 := by
  rw [refined_cubic_interval_eq (piece := 316) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40705. -/
private def word40704 : ℕ :=
  eval% refinedCubicLoopPiece 40704 128 317

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40704 : refinedPackInterval 40704 128 = word40704 := by
  rw [refined_cubic_interval_eq (piece := 317) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 40833. -/
private def word40832 : ℕ :=
  eval% refinedCubicLoopPiece 40832 128 318

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval40832 : refinedPackInterval 40832 128 = word40832 := by
  rw [refined_cubic_interval_eq (piece := 318) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word39936_256 : ℕ :=
  word39936 + (2 ^ 128) ^ 128 * word40064

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39936_256 : refinedPackInterval 39936 256 = word39936_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval39936,
    show 39936 + 128 = 40064 from rfl, interval40064, word39936_256]

/-- Pack consecutive certified intervals in one word. -/
private def word40192_256 : ℕ :=
  word40192 + (2 ^ 128) ^ 128 * word40320

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40192_256 : refinedPackInterval 40192 256 = word40192_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval40192,
    show 40192 + 128 = 40320 from rfl, interval40320, word40192_256]

/-- Pack consecutive certified intervals in one word. -/
private def word39936_512 : ℕ :=
  word39936_256 + (2 ^ 128) ^ 256 * word40192_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39936_512 : refinedPackInterval 39936 512 = word39936_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval39936_256,
    show 39936 + 256 = 40192 from rfl, interval40192_256, word39936_512]

/-- Pack consecutive certified intervals in one word. -/
private def word40448_256 : ℕ :=
  word40448 + (2 ^ 128) ^ 128 * word40576

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40448_256 : refinedPackInterval 40448 256 = word40448_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval40448,
    show 40448 + 128 = 40576 from rfl, interval40576, word40448_256]

/-- Pack consecutive certified intervals in one word. -/
private def word40704_256 : ℕ :=
  word40704 + (2 ^ 128) ^ 128 * word40832

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40704_256 : refinedPackInterval 40704 256 = word40704_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval40704,
    show 40704 + 128 = 40832 from rfl, interval40832, word40704_256]

/-- Pack consecutive certified intervals in one word. -/
private def word40448_512 : ℕ :=
  word40448_256 + (2 ^ 128) ^ 256 * word40704_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval40448_512 : refinedPackInterval 40448 512 = word40448_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval40448_256,
    show 40448 + 256 = 40704 from rfl, interval40704_256, word40448_512]

/-- Pack consecutive certified intervals in one word. -/
private def word39936_1024 : ℕ :=
  word39936_512 + (2 ^ 128) ^ 512 * word40448_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39936_1024 : refinedPackInterval 39936 1024 = word39936_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval39936_512,
    show 39936 + 512 = 40448 from rfl, interval40448_512, word39936_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord39936 : ℕ :=
  word39936_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_39936 : refinedPackInterval 39936 1024 = cubicWord39936 :=
  interval39936_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
