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

/-! # Packed cubic spline interval beginning at 35840 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 35841. -/
private def word35840 : ℕ :=
  eval% refinedCubicLoopPiece 35840 128 279

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35840 : refinedPackInterval 35840 128 = word35840 := by
  rw [refined_cubic_interval_eq (piece := 279) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35969. -/
private def word35968 : ℕ :=
  eval% refinedCubicLoopPiece 35968 128 280

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35968 : refinedPackInterval 35968 128 = word35968 := by
  rw [refined_cubic_interval_eq (piece := 280) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36097. -/
private def word36096 : ℕ :=
  eval% refinedCubicLoopPiece 36096 128 281

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36096 : refinedPackInterval 36096 128 = word36096 := by
  rw [refined_cubic_interval_eq (piece := 281) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36225. -/
private def word36224 : ℕ :=
  eval% refinedCubicLoopPiece 36224 128 282

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36224 : refinedPackInterval 36224 128 = word36224 := by
  rw [refined_cubic_interval_eq (piece := 282) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36353. -/
private def word36352 : ℕ :=
  eval% refinedCubicLoopPiece 36352 128 283

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36352 : refinedPackInterval 36352 128 = word36352 := by
  rw [refined_cubic_interval_eq (piece := 283) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36481. -/
private def word36480 : ℕ :=
  eval% refinedCubicLoopPiece 36480 128 284

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36480 : refinedPackInterval 36480 128 = word36480 := by
  rw [refined_cubic_interval_eq (piece := 284) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36609. -/
private def word36608 : ℕ :=
  eval% refinedCubicLoopPiece 36608 128 285

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36608 : refinedPackInterval 36608 128 = word36608 := by
  rw [refined_cubic_interval_eq (piece := 285) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 36737. -/
private def word36736 : ℕ :=
  eval% refinedCubicLoopPiece 36736 128 286

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval36736 : refinedPackInterval 36736 128 = word36736 := by
  rw [refined_cubic_interval_eq (piece := 286) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word35840_256 : ℕ :=
  word35840 + (2 ^ 128) ^ 128 * word35968

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35840_256 : refinedPackInterval 35840 256 = word35840_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval35840,
    show 35840 + 128 = 35968 from rfl, interval35968, word35840_256]

/-- Pack consecutive certified intervals in one word. -/
private def word36096_256 : ℕ :=
  word36096 + (2 ^ 128) ^ 128 * word36224

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36096_256 : refinedPackInterval 36096 256 = word36096_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval36096,
    show 36096 + 128 = 36224 from rfl, interval36224, word36096_256]

/-- Pack consecutive certified intervals in one word. -/
private def word35840_512 : ℕ :=
  word35840_256 + (2 ^ 128) ^ 256 * word36096_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35840_512 : refinedPackInterval 35840 512 = word35840_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval35840_256,
    show 35840 + 256 = 36096 from rfl, interval36096_256, word35840_512]

/-- Pack consecutive certified intervals in one word. -/
private def word36352_256 : ℕ :=
  word36352 + (2 ^ 128) ^ 128 * word36480

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36352_256 : refinedPackInterval 36352 256 = word36352_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval36352,
    show 36352 + 128 = 36480 from rfl, interval36480, word36352_256]

/-- Pack consecutive certified intervals in one word. -/
private def word36608_256 : ℕ :=
  word36608 + (2 ^ 128) ^ 128 * word36736

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36608_256 : refinedPackInterval 36608 256 = word36608_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval36608,
    show 36608 + 128 = 36736 from rfl, interval36736, word36608_256]

/-- Pack consecutive certified intervals in one word. -/
private def word36352_512 : ℕ :=
  word36352_256 + (2 ^ 128) ^ 256 * word36608_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval36352_512 : refinedPackInterval 36352 512 = word36352_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval36352_256,
    show 36352 + 256 = 36608 from rfl, interval36608_256, word36352_512]

/-- Pack consecutive certified intervals in one word. -/
private def word35840_1024 : ℕ :=
  word35840_512 + (2 ^ 128) ^ 512 * word36352_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35840_1024 : refinedPackInterval 35840 1024 = word35840_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval35840_512,
    show 35840 + 512 = 36352 from rfl, interval36352_512, word35840_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord35840 : ℕ :=
  word35840_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_35840 : refinedPackInterval 35840 1024 = cubicWord35840 :=
  interval35840_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
