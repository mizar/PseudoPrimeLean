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

/-! # Packed cubic spline interval beginning at 2048 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 2049. -/
private def word2048 : ℕ :=
  eval% refinedCubicLoopPiece 2048 128 15

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2048 : refinedPackInterval 2048 128 = word2048 := by
  rw [refined_cubic_interval_eq (piece := 15) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2177. -/
private def word2176 : ℕ :=
  eval% refinedCubicLoopPiece 2176 128 16

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2176 : refinedPackInterval 2176 128 = word2176 := by
  rw [refined_cubic_interval_eq (piece := 16) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2305. -/
private def word2304 : ℕ :=
  eval% refinedCubicLoopPiece 2304 128 17

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2304 : refinedPackInterval 2304 128 = word2304 := by
  rw [refined_cubic_interval_eq (piece := 17) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2433. -/
private def word2432 : ℕ :=
  eval% refinedCubicLoopPiece 2432 128 18

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2432 : refinedPackInterval 2432 128 = word2432 := by
  rw [refined_cubic_interval_eq (piece := 18) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2561. -/
private def word2560 : ℕ :=
  eval% refinedCubicLoopPiece 2560 128 19

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2560 : refinedPackInterval 2560 128 = word2560 := by
  rw [refined_cubic_interval_eq (piece := 19) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2689. -/
private def word2688 : ℕ :=
  eval% refinedCubicLoopPiece 2688 128 20

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2688 : refinedPackInterval 2688 128 = word2688 := by
  rw [refined_cubic_interval_eq (piece := 20) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2817. -/
private def word2816 : ℕ :=
  eval% refinedCubicLoopPiece 2816 128 21

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2816 : refinedPackInterval 2816 128 = word2816 := by
  rw [refined_cubic_interval_eq (piece := 21) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 2945. -/
private def word2944 : ℕ :=
  eval% refinedCubicLoopPiece 2944 128 22

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval2944 : refinedPackInterval 2944 128 = word2944 := by
  rw [refined_cubic_interval_eq (piece := 22) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word2048_256 : ℕ :=
  word2048 + (2 ^ 128) ^ 128 * word2176

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2048_256 : refinedPackInterval 2048 256 = word2048_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval2048,
    show 2048 + 128 = 2176 from rfl, interval2176, word2048_256]

/-- Pack consecutive certified intervals in one word. -/
private def word2304_256 : ℕ :=
  word2304 + (2 ^ 128) ^ 128 * word2432

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2304_256 : refinedPackInterval 2304 256 = word2304_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval2304,
    show 2304 + 128 = 2432 from rfl, interval2432, word2304_256]

/-- Pack consecutive certified intervals in one word. -/
private def word2048_512 : ℕ :=
  word2048_256 + (2 ^ 128) ^ 256 * word2304_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2048_512 : refinedPackInterval 2048 512 = word2048_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval2048_256,
    show 2048 + 256 = 2304 from rfl, interval2304_256, word2048_512]

/-- Pack consecutive certified intervals in one word. -/
private def word2560_256 : ℕ :=
  word2560 + (2 ^ 128) ^ 128 * word2688

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2560_256 : refinedPackInterval 2560 256 = word2560_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval2560,
    show 2560 + 128 = 2688 from rfl, interval2688, word2560_256]

/-- Pack consecutive certified intervals in one word. -/
private def word2816_256 : ℕ :=
  word2816 + (2 ^ 128) ^ 128 * word2944

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2816_256 : refinedPackInterval 2816 256 = word2816_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval2816,
    show 2816 + 128 = 2944 from rfl, interval2944, word2816_256]

/-- Pack consecutive certified intervals in one word. -/
private def word2560_512 : ℕ :=
  word2560_256 + (2 ^ 128) ^ 256 * word2816_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2560_512 : refinedPackInterval 2560 512 = word2560_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval2560_256,
    show 2560 + 256 = 2816 from rfl, interval2816_256, word2560_512]

/-- Pack consecutive certified intervals in one word. -/
private def word2048_1024 : ℕ :=
  word2048_512 + (2 ^ 128) ^ 512 * word2560_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval2048_1024 : refinedPackInterval 2048 1024 = word2048_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval2048_512,
    show 2048 + 512 = 2560 from rfl, interval2560_512, word2048_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord2048 : ℕ :=
  word2048_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_2048 : refinedPackInterval 2048 1024 = cubicWord2048 :=
  interval2048_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
