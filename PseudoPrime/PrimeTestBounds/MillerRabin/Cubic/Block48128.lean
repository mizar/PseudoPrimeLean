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

/-! # Packed cubic spline interval beginning at 48128 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 48129. -/
private def word48128 : ℕ :=
  eval% refinedCubicLoopPiece 48128 128 375

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48128 : refinedPackInterval 48128 128 = word48128 := by
  rw [refined_cubic_interval_eq (piece := 375) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48257. -/
private def word48256 : ℕ :=
  eval% refinedCubicLoopPiece 48256 128 376

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48256 : refinedPackInterval 48256 128 = word48256 := by
  rw [refined_cubic_interval_eq (piece := 376) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48385. -/
private def word48384 : ℕ :=
  eval% refinedCubicLoopPiece 48384 128 377

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48384 : refinedPackInterval 48384 128 = word48384 := by
  rw [refined_cubic_interval_eq (piece := 377) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48513. -/
private def word48512 : ℕ :=
  eval% refinedCubicLoopPiece 48512 128 378

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48512 : refinedPackInterval 48512 128 = word48512 := by
  rw [refined_cubic_interval_eq (piece := 378) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48641. -/
private def word48640 : ℕ :=
  eval% refinedCubicLoopPiece 48640 128 379

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48640 : refinedPackInterval 48640 128 = word48640 := by
  rw [refined_cubic_interval_eq (piece := 379) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48769. -/
private def word48768 : ℕ :=
  eval% refinedCubicLoopPiece 48768 128 380

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48768 : refinedPackInterval 48768 128 = word48768 := by
  rw [refined_cubic_interval_eq (piece := 380) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48897. -/
private def word48896 : ℕ :=
  eval% refinedCubicLoopPiece 48896 128 381

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48896 : refinedPackInterval 48896 128 = word48896 := by
  rw [refined_cubic_interval_eq (piece := 381) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 49025. -/
private def word49024 : ℕ :=
  eval% refinedCubicLoopPiece 49024 128 382

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval49024 : refinedPackInterval 49024 128 = word49024 := by
  rw [refined_cubic_interval_eq (piece := 382) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word48128_256 : ℕ :=
  word48128 + (2 ^ 128) ^ 128 * word48256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48128_256 : refinedPackInterval 48128 256 = word48128_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval48128,
    show 48128 + 128 = 48256 from rfl, interval48256, word48128_256]

/-- Pack consecutive certified intervals in one word. -/
private def word48384_256 : ℕ :=
  word48384 + (2 ^ 128) ^ 128 * word48512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48384_256 : refinedPackInterval 48384 256 = word48384_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval48384,
    show 48384 + 128 = 48512 from rfl, interval48512, word48384_256]

/-- Pack consecutive certified intervals in one word. -/
private def word48128_512 : ℕ :=
  word48128_256 + (2 ^ 128) ^ 256 * word48384_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48128_512 : refinedPackInterval 48128 512 = word48128_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval48128_256,
    show 48128 + 256 = 48384 from rfl, interval48384_256, word48128_512]

/-- Pack consecutive certified intervals in one word. -/
private def word48640_256 : ℕ :=
  word48640 + (2 ^ 128) ^ 128 * word48768

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48640_256 : refinedPackInterval 48640 256 = word48640_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval48640,
    show 48640 + 128 = 48768 from rfl, interval48768, word48640_256]

/-- Pack consecutive certified intervals in one word. -/
private def word48896_256 : ℕ :=
  word48896 + (2 ^ 128) ^ 128 * word49024

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48896_256 : refinedPackInterval 48896 256 = word48896_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval48896,
    show 48896 + 128 = 49024 from rfl, interval49024, word48896_256]

/-- Pack consecutive certified intervals in one word. -/
private def word48640_512 : ℕ :=
  word48640_256 + (2 ^ 128) ^ 256 * word48896_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48640_512 : refinedPackInterval 48640 512 = word48640_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval48640_256,
    show 48640 + 256 = 48896 from rfl, interval48896_256, word48640_512]

/-- Pack consecutive certified intervals in one word. -/
private def word48128_1024 : ℕ :=
  word48128_512 + (2 ^ 128) ^ 512 * word48640_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval48128_1024 : refinedPackInterval 48128 1024 = word48128_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval48128_512,
    show 48128 + 512 = 48640 from rfl, interval48640_512, word48128_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord48128 : ℕ :=
  word48128_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_48128 : refinedPackInterval 48128 1024 = cubicWord48128 :=
  interval48128_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
