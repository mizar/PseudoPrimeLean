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

/-! # Packed cubic spline interval beginning at 25600 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 25601. -/
private def word25600 : ℕ :=
  eval% refinedCubicLoopPiece 25600 128 199

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25600 : refinedPackInterval 25600 128 = word25600 := by
  rw [refined_cubic_interval_eq (piece := 199) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25729. -/
private def word25728 : ℕ :=
  eval% refinedCubicLoopPiece 25728 128 200

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25728 : refinedPackInterval 25728 128 = word25728 := by
  rw [refined_cubic_interval_eq (piece := 200) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25857. -/
private def word25856 : ℕ :=
  eval% refinedCubicLoopPiece 25856 128 201

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25856 : refinedPackInterval 25856 128 = word25856 := by
  rw [refined_cubic_interval_eq (piece := 201) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25985. -/
private def word25984 : ℕ :=
  eval% refinedCubicLoopPiece 25984 128 202

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25984 : refinedPackInterval 25984 128 = word25984 := by
  rw [refined_cubic_interval_eq (piece := 202) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26113. -/
private def word26112 : ℕ :=
  eval% refinedCubicLoopPiece 26112 128 203

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26112 : refinedPackInterval 26112 128 = word26112 := by
  rw [refined_cubic_interval_eq (piece := 203) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26241. -/
private def word26240 : ℕ :=
  eval% refinedCubicLoopPiece 26240 128 204

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26240 : refinedPackInterval 26240 128 = word26240 := by
  rw [refined_cubic_interval_eq (piece := 204) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26369. -/
private def word26368 : ℕ :=
  eval% refinedCubicLoopPiece 26368 128 205

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26368 : refinedPackInterval 26368 128 = word26368 := by
  rw [refined_cubic_interval_eq (piece := 205) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26497. -/
private def word26496 : ℕ :=
  eval% refinedCubicLoopPiece 26496 128 206

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26496 : refinedPackInterval 26496 128 = word26496 := by
  rw [refined_cubic_interval_eq (piece := 206) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word25600_256 : ℕ :=
  word25600 + (2 ^ 128) ^ 128 * word25728

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25600_256 : refinedPackInterval 25600 256 = word25600_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval25600,
    show 25600 + 128 = 25728 from rfl, interval25728, word25600_256]

/-- Pack consecutive certified intervals in one word. -/
private def word25856_256 : ℕ :=
  word25856 + (2 ^ 128) ^ 128 * word25984

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25856_256 : refinedPackInterval 25856 256 = word25856_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval25856,
    show 25856 + 128 = 25984 from rfl, interval25984, word25856_256]

/-- Pack consecutive certified intervals in one word. -/
private def word25600_512 : ℕ :=
  word25600_256 + (2 ^ 128) ^ 256 * word25856_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25600_512 : refinedPackInterval 25600 512 = word25600_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval25600_256,
    show 25600 + 256 = 25856 from rfl, interval25856_256, word25600_512]

/-- Pack consecutive certified intervals in one word. -/
private def word26112_256 : ℕ :=
  word26112 + (2 ^ 128) ^ 128 * word26240

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26112_256 : refinedPackInterval 26112 256 = word26112_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval26112,
    show 26112 + 128 = 26240 from rfl, interval26240, word26112_256]

/-- Pack consecutive certified intervals in one word. -/
private def word26368_256 : ℕ :=
  word26368 + (2 ^ 128) ^ 128 * word26496

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26368_256 : refinedPackInterval 26368 256 = word26368_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval26368,
    show 26368 + 128 = 26496 from rfl, interval26496, word26368_256]

/-- Pack consecutive certified intervals in one word. -/
private def word26112_512 : ℕ :=
  word26112_256 + (2 ^ 128) ^ 256 * word26368_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26112_512 : refinedPackInterval 26112 512 = word26112_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval26112_256,
    show 26112 + 256 = 26368 from rfl, interval26368_256, word26112_512]

/-- Pack consecutive certified intervals in one word. -/
private def word25600_1024 : ℕ :=
  word25600_512 + (2 ^ 128) ^ 512 * word26112_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25600_1024 : refinedPackInterval 25600 1024 = word25600_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval25600_512,
    show 25600 + 512 = 26112 from rfl, interval26112_512, word25600_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord25600 : ℕ :=
  word25600_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_25600 : refinedPackInterval 25600 1024 = cubicWord25600 :=
  interval25600_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
