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

/-! # Packed cubic spline interval beginning at 29696 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 29697. -/
private def word29696 : ℕ :=
  eval% refinedCubicLoopPiece 29696 128 231

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29696 : refinedPackInterval 29696 128 = word29696 := by
  rw [refined_cubic_interval_eq (piece := 231) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29825. -/
private def word29824 : ℕ :=
  eval% refinedCubicLoopPiece 29824 128 232

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29824 : refinedPackInterval 29824 128 = word29824 := by
  rw [refined_cubic_interval_eq (piece := 232) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29953. -/
private def word29952 : ℕ :=
  eval% refinedCubicLoopPiece 29952 128 233

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29952 : refinedPackInterval 29952 128 = word29952 := by
  rw [refined_cubic_interval_eq (piece := 233) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30081. -/
private def word30080 : ℕ :=
  eval% refinedCubicLoopPiece 30080 128 234

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30080 : refinedPackInterval 30080 128 = word30080 := by
  rw [refined_cubic_interval_eq (piece := 234) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30209. -/
private def word30208 : ℕ :=
  eval% refinedCubicLoopPiece 30208 128 235

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30208 : refinedPackInterval 30208 128 = word30208 := by
  rw [refined_cubic_interval_eq (piece := 235) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30337. -/
private def word30336 : ℕ :=
  eval% refinedCubicLoopPiece 30336 128 236

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30336 : refinedPackInterval 30336 128 = word30336 := by
  rw [refined_cubic_interval_eq (piece := 236) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30465. -/
private def word30464 : ℕ :=
  eval% refinedCubicLoopPiece 30464 128 237

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30464 : refinedPackInterval 30464 128 = word30464 := by
  rw [refined_cubic_interval_eq (piece := 237) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30593. -/
private def word30592 : ℕ :=
  eval% refinedCubicLoopPiece 30592 128 238

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30592 : refinedPackInterval 30592 128 = word30592 := by
  rw [refined_cubic_interval_eq (piece := 238) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word29696_256 : ℕ :=
  word29696 + (2 ^ 128) ^ 128 * word29824

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29696_256 : refinedPackInterval 29696 256 = word29696_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval29696,
    show 29696 + 128 = 29824 from rfl, interval29824, word29696_256]

/-- Pack consecutive certified intervals in one word. -/
private def word29952_256 : ℕ :=
  word29952 + (2 ^ 128) ^ 128 * word30080

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29952_256 : refinedPackInterval 29952 256 = word29952_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval29952,
    show 29952 + 128 = 30080 from rfl, interval30080, word29952_256]

/-- Pack consecutive certified intervals in one word. -/
private def word29696_512 : ℕ :=
  word29696_256 + (2 ^ 128) ^ 256 * word29952_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29696_512 : refinedPackInterval 29696 512 = word29696_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval29696_256,
    show 29696 + 256 = 29952 from rfl, interval29952_256, word29696_512]

/-- Pack consecutive certified intervals in one word. -/
private def word30208_256 : ℕ :=
  word30208 + (2 ^ 128) ^ 128 * word30336

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30208_256 : refinedPackInterval 30208 256 = word30208_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval30208,
    show 30208 + 128 = 30336 from rfl, interval30336, word30208_256]

/-- Pack consecutive certified intervals in one word. -/
private def word30464_256 : ℕ :=
  word30464 + (2 ^ 128) ^ 128 * word30592

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30464_256 : refinedPackInterval 30464 256 = word30464_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval30464,
    show 30464 + 128 = 30592 from rfl, interval30592, word30464_256]

/-- Pack consecutive certified intervals in one word. -/
private def word30208_512 : ℕ :=
  word30208_256 + (2 ^ 128) ^ 256 * word30464_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30208_512 : refinedPackInterval 30208 512 = word30208_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval30208_256,
    show 30208 + 256 = 30464 from rfl, interval30464_256, word30208_512]

/-- Pack consecutive certified intervals in one word. -/
private def word29696_1024 : ℕ :=
  word29696_512 + (2 ^ 128) ^ 512 * word30208_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29696_1024 : refinedPackInterval 29696 1024 = word29696_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval29696_512,
    show 29696 + 512 = 30208 from rfl, interval30208_512, word29696_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord29696 : ℕ :=
  word29696_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_29696 : refinedPackInterval 29696 1024 = cubicWord29696 :=
  interval29696_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
