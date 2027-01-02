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

/-! # Packed cubic spline interval beginning at 61440 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 61441. -/
private def word61440 : ℕ :=
  eval% refinedCubicLoopPiece 61440 128 479

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61440 : refinedPackInterval 61440 128 = word61440 := by
  rw [refined_cubic_interval_eq (piece := 479) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61569. -/
private def word61568 : ℕ :=
  eval% refinedCubicLoopPiece 61568 128 480

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61568 : refinedPackInterval 61568 128 = word61568 := by
  rw [refined_cubic_interval_eq (piece := 480) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61697. -/
private def word61696 : ℕ :=
  eval% refinedCubicLoopPiece 61696 128 481

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61696 : refinedPackInterval 61696 128 = word61696 := by
  rw [refined_cubic_interval_eq (piece := 481) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61825. -/
private def word61824 : ℕ :=
  eval% refinedCubicLoopPiece 61824 128 482

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61824 : refinedPackInterval 61824 128 = word61824 := by
  rw [refined_cubic_interval_eq (piece := 482) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 61953. -/
private def word61952 : ℕ :=
  eval% refinedCubicLoopPiece 61952 128 483

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval61952 : refinedPackInterval 61952 128 = word61952 := by
  rw [refined_cubic_interval_eq (piece := 483) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62081. -/
private def word62080 : ℕ :=
  eval% refinedCubicLoopPiece 62080 128 484

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62080 : refinedPackInterval 62080 128 = word62080 := by
  rw [refined_cubic_interval_eq (piece := 484) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62209. -/
private def word62208 : ℕ :=
  eval% refinedCubicLoopPiece 62208 128 485

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62208 : refinedPackInterval 62208 128 = word62208 := by
  rw [refined_cubic_interval_eq (piece := 485) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62337. -/
private def word62336 : ℕ :=
  eval% refinedCubicLoopPiece 62336 128 486

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62336 : refinedPackInterval 62336 128 = word62336 := by
  rw [refined_cubic_interval_eq (piece := 486) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word61440_256 : ℕ :=
  word61440 + (2 ^ 128) ^ 128 * word61568

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61440_256 : refinedPackInterval 61440 256 = word61440_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval61440,
    show 61440 + 128 = 61568 from rfl, interval61568, word61440_256]

/-- Pack consecutive certified intervals in one word. -/
private def word61696_256 : ℕ :=
  word61696 + (2 ^ 128) ^ 128 * word61824

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61696_256 : refinedPackInterval 61696 256 = word61696_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval61696,
    show 61696 + 128 = 61824 from rfl, interval61824, word61696_256]

/-- Pack consecutive certified intervals in one word. -/
private def word61440_512 : ℕ :=
  word61440_256 + (2 ^ 128) ^ 256 * word61696_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61440_512 : refinedPackInterval 61440 512 = word61440_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval61440_256,
    show 61440 + 256 = 61696 from rfl, interval61696_256, word61440_512]

/-- Pack consecutive certified intervals in one word. -/
private def word61952_256 : ℕ :=
  word61952 + (2 ^ 128) ^ 128 * word62080

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61952_256 : refinedPackInterval 61952 256 = word61952_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval61952,
    show 61952 + 128 = 62080 from rfl, interval62080, word61952_256]

/-- Pack consecutive certified intervals in one word. -/
private def word62208_256 : ℕ :=
  word62208 + (2 ^ 128) ^ 128 * word62336

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62208_256 : refinedPackInterval 62208 256 = word62208_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval62208,
    show 62208 + 128 = 62336 from rfl, interval62336, word62208_256]

/-- Pack consecutive certified intervals in one word. -/
private def word61952_512 : ℕ :=
  word61952_256 + (2 ^ 128) ^ 256 * word62208_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61952_512 : refinedPackInterval 61952 512 = word61952_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval61952_256,
    show 61952 + 256 = 62208 from rfl, interval62208_256, word61952_512]

/-- Pack consecutive certified intervals in one word. -/
private def word61440_1024 : ℕ :=
  word61440_512 + (2 ^ 128) ^ 512 * word61952_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval61440_1024 : refinedPackInterval 61440 1024 = word61440_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval61440_512,
    show 61440 + 512 = 61952 from rfl, interval61952_512, word61440_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord61440 : ℕ :=
  word61440_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_61440 : refinedPackInterval 61440 1024 = cubicWord61440 :=
  interval61440_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
