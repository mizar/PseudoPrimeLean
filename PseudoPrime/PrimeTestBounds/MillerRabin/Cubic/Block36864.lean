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

/-! # Packed cubic spline interval beginning at 36864 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 36865. -/
private def word36864 : ℕ :=
  eval% refinedCubicLoopPiece 36864 128 287

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36864 : refinedPackInterval 36864 128 = word36864 := by
  rw [refined_cubic_interval_eq (piece := 287) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36993. -/
private def word36992 : ℕ :=
  eval% refinedCubicLoopPiece 36992 128 288

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36992 : refinedPackInterval 36992 128 = word36992 := by
  rw [refined_cubic_interval_eq (piece := 288) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37121. -/
private def word37120 : ℕ :=
  eval% refinedCubicLoopPiece 37120 128 289

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37120 : refinedPackInterval 37120 128 = word37120 := by
  rw [refined_cubic_interval_eq (piece := 289) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37249. -/
private def word37248 : ℕ :=
  eval% refinedCubicLoopPiece 37248 128 290

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37248 : refinedPackInterval 37248 128 = word37248 := by
  rw [refined_cubic_interval_eq (piece := 290) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37377. -/
private def word37376 : ℕ :=
  eval% refinedCubicLoopPiece 37376 128 291

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37376 : refinedPackInterval 37376 128 = word37376 := by
  rw [refined_cubic_interval_eq (piece := 291) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37505. -/
private def word37504 : ℕ :=
  eval% refinedCubicLoopPiece 37504 128 292

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37504 : refinedPackInterval 37504 128 = word37504 := by
  rw [refined_cubic_interval_eq (piece := 292) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37633. -/
private def word37632 : ℕ :=
  eval% refinedCubicLoopPiece 37632 128 293

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37632 : refinedPackInterval 37632 128 = word37632 := by
  rw [refined_cubic_interval_eq (piece := 293) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 37761. -/
private def word37760 : ℕ :=
  eval% refinedCubicLoopPiece 37760 128 294

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval37760 : refinedPackInterval 37760 128 = word37760 := by
  rw [refined_cubic_interval_eq (piece := 294) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word36864_256 : ℕ :=
  word36864 + (2 ^ 128) ^ 128 * word36992

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36864_256 : refinedPackInterval 36864 256 = word36864_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval36864,
    show 36864 + 128 = 36992 from rfl, interval36992, word36864_256]

/-- Pack consecutive certified intervals in one word. -/
private def word37120_256 : ℕ :=
  word37120 + (2 ^ 128) ^ 128 * word37248

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37120_256 : refinedPackInterval 37120 256 = word37120_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval37120,
    show 37120 + 128 = 37248 from rfl, interval37248, word37120_256]

/-- Pack consecutive certified intervals in one word. -/
private def word36864_512 : ℕ :=
  word36864_256 + (2 ^ 128) ^ 256 * word37120_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36864_512 : refinedPackInterval 36864 512 = word36864_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval36864_256,
    show 36864 + 256 = 37120 from rfl, interval37120_256, word36864_512]

/-- Pack consecutive certified intervals in one word. -/
private def word37376_256 : ℕ :=
  word37376 + (2 ^ 128) ^ 128 * word37504

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37376_256 : refinedPackInterval 37376 256 = word37376_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval37376,
    show 37376 + 128 = 37504 from rfl, interval37504, word37376_256]

/-- Pack consecutive certified intervals in one word. -/
private def word37632_256 : ℕ :=
  word37632 + (2 ^ 128) ^ 128 * word37760

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37632_256 : refinedPackInterval 37632 256 = word37632_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval37632,
    show 37632 + 128 = 37760 from rfl, interval37760, word37632_256]

/-- Pack consecutive certified intervals in one word. -/
private def word37376_512 : ℕ :=
  word37376_256 + (2 ^ 128) ^ 256 * word37632_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval37376_512 : refinedPackInterval 37376 512 = word37376_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval37376_256,
    show 37376 + 256 = 37632 from rfl, interval37632_256, word37376_512]

/-- Pack consecutive certified intervals in one word. -/
private def word36864_1024 : ℕ :=
  word36864_512 + (2 ^ 128) ^ 512 * word37376_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36864_1024 : refinedPackInterval 36864 1024 = word36864_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval36864_512,
    show 36864 + 512 = 37376 from rfl, interval37376_512, word36864_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord36864 : ℕ :=
  word36864_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_36864 : refinedPackInterval 36864 1024 = cubicWord36864 :=
  interval36864_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
