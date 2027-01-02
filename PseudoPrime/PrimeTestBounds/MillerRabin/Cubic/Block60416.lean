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

/-! # Packed cubic spline interval beginning at 60416 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 60417. -/
private def word60416 : ℕ :=
  eval% refinedCubicLoopPiece 60416 128 471

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60416 : refinedPackInterval 60416 128 = word60416 := by
  rw [refined_cubic_interval_eq (piece := 471) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60545. -/
private def word60544 : ℕ :=
  eval% refinedCubicLoopPiece 60544 128 472

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60544 : refinedPackInterval 60544 128 = word60544 := by
  rw [refined_cubic_interval_eq (piece := 472) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60673. -/
private def word60672 : ℕ :=
  eval% refinedCubicLoopPiece 60672 128 473

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60672 : refinedPackInterval 60672 128 = word60672 := by
  rw [refined_cubic_interval_eq (piece := 473) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60801. -/
private def word60800 : ℕ :=
  eval% refinedCubicLoopPiece 60800 128 474

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60800 : refinedPackInterval 60800 128 = word60800 := by
  rw [refined_cubic_interval_eq (piece := 474) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 60929. -/
private def word60928 : ℕ :=
  eval% refinedCubicLoopPiece 60928 128 475

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval60928 : refinedPackInterval 60928 128 = word60928 := by
  rw [refined_cubic_interval_eq (piece := 475) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61057. -/
private def word61056 : ℕ :=
  eval% refinedCubicLoopPiece 61056 128 476

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61056 : refinedPackInterval 61056 128 = word61056 := by
  rw [refined_cubic_interval_eq (piece := 476) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61185. -/
private def word61184 : ℕ :=
  eval% refinedCubicLoopPiece 61184 128 477

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61184 : refinedPackInterval 61184 128 = word61184 := by
  rw [refined_cubic_interval_eq (piece := 477) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61313. -/
private def word61312 : ℕ :=
  eval% refinedCubicLoopPiece 61312 128 478

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61312 : refinedPackInterval 61312 128 = word61312 := by
  rw [refined_cubic_interval_eq (piece := 478) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word60416_256 : ℕ :=
  word60416 + (2 ^ 128) ^ 128 * word60544

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60416_256 : refinedPackInterval 60416 256 = word60416_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval60416,
    show 60416 + 128 = 60544 from rfl, interval60544, word60416_256]

/-- Pack consecutive certified intervals in one word. -/
private def word60672_256 : ℕ :=
  word60672 + (2 ^ 128) ^ 128 * word60800

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60672_256 : refinedPackInterval 60672 256 = word60672_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval60672,
    show 60672 + 128 = 60800 from rfl, interval60800, word60672_256]

/-- Pack consecutive certified intervals in one word. -/
private def word60416_512 : ℕ :=
  word60416_256 + (2 ^ 128) ^ 256 * word60672_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60416_512 : refinedPackInterval 60416 512 = word60416_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval60416_256,
    show 60416 + 256 = 60672 from rfl, interval60672_256, word60416_512]

/-- Pack consecutive certified intervals in one word. -/
private def word60928_256 : ℕ :=
  word60928 + (2 ^ 128) ^ 128 * word61056

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60928_256 : refinedPackInterval 60928 256 = word60928_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval60928,
    show 60928 + 128 = 61056 from rfl, interval61056, word60928_256]

/-- Pack consecutive certified intervals in one word. -/
private def word61184_256 : ℕ :=
  word61184 + (2 ^ 128) ^ 128 * word61312

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61184_256 : refinedPackInterval 61184 256 = word61184_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval61184,
    show 61184 + 128 = 61312 from rfl, interval61312, word61184_256]

/-- Pack consecutive certified intervals in one word. -/
private def word60928_512 : ℕ :=
  word60928_256 + (2 ^ 128) ^ 256 * word61184_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60928_512 : refinedPackInterval 60928 512 = word60928_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval60928_256,
    show 60928 + 256 = 61184 from rfl, interval61184_256, word60928_512]

/-- Pack consecutive certified intervals in one word. -/
private def word60416_1024 : ℕ :=
  word60416_512 + (2 ^ 128) ^ 512 * word60928_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval60416_1024 : refinedPackInterval 60416 1024 = word60416_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval60416_512,
    show 60416 + 512 = 60928 from rfl, interval60928_512, word60416_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord60416 : ℕ :=
  word60416_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_60416 : refinedPackInterval 60416 1024 = cubicWord60416 :=
  interval60416_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
