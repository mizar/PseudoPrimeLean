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

/-! # Packed cubic spline interval beginning at 34816 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 34817. -/
private def word34816 : ℕ :=
  eval% refinedCubicLoopPiece 34816 128 271

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34816 : refinedPackInterval 34816 128 = word34816 := by
  rw [refined_cubic_interval_eq (piece := 271) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 34945. -/
private def word34944 : ℕ :=
  eval% refinedCubicLoopPiece 34944 128 272

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval34944 : refinedPackInterval 34944 128 = word34944 := by
  rw [refined_cubic_interval_eq (piece := 272) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35073. -/
private def word35072 : ℕ :=
  eval% refinedCubicLoopPiece 35072 128 273

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35072 : refinedPackInterval 35072 128 = word35072 := by
  rw [refined_cubic_interval_eq (piece := 273) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35201. -/
private def word35200 : ℕ :=
  eval% refinedCubicLoopPiece 35200 128 274

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35200 : refinedPackInterval 35200 128 = word35200 := by
  rw [refined_cubic_interval_eq (piece := 274) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35329. -/
private def word35328 : ℕ :=
  eval% refinedCubicLoopPiece 35328 128 275

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35328 : refinedPackInterval 35328 128 = word35328 := by
  rw [refined_cubic_interval_eq (piece := 275) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35457. -/
private def word35456 : ℕ :=
  eval% refinedCubicLoopPiece 35456 128 276

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35456 : refinedPackInterval 35456 128 = word35456 := by
  rw [refined_cubic_interval_eq (piece := 276) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35585. -/
private def word35584 : ℕ :=
  eval% refinedCubicLoopPiece 35584 128 277

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35584 : refinedPackInterval 35584 128 = word35584 := by
  rw [refined_cubic_interval_eq (piece := 277) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 35713. -/
private def word35712 : ℕ :=
  eval% refinedCubicLoopPiece 35712 128 278

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval35712 : refinedPackInterval 35712 128 = word35712 := by
  rw [refined_cubic_interval_eq (piece := 278) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word34816_256 : ℕ :=
  word34816 + (2 ^ 128) ^ 128 * word34944

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34816_256 : refinedPackInterval 34816 256 = word34816_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval34816,
    show 34816 + 128 = 34944 from rfl, interval34944, word34816_256]

/-- Pack consecutive certified intervals in one word. -/
private def word35072_256 : ℕ :=
  word35072 + (2 ^ 128) ^ 128 * word35200

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35072_256 : refinedPackInterval 35072 256 = word35072_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval35072,
    show 35072 + 128 = 35200 from rfl, interval35200, word35072_256]

/-- Pack consecutive certified intervals in one word. -/
private def word34816_512 : ℕ :=
  word34816_256 + (2 ^ 128) ^ 256 * word35072_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34816_512 : refinedPackInterval 34816 512 = word34816_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval34816_256,
    show 34816 + 256 = 35072 from rfl, interval35072_256, word34816_512]

/-- Pack consecutive certified intervals in one word. -/
private def word35328_256 : ℕ :=
  word35328 + (2 ^ 128) ^ 128 * word35456

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35328_256 : refinedPackInterval 35328 256 = word35328_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval35328,
    show 35328 + 128 = 35456 from rfl, interval35456, word35328_256]

/-- Pack consecutive certified intervals in one word. -/
private def word35584_256 : ℕ :=
  word35584 + (2 ^ 128) ^ 128 * word35712

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35584_256 : refinedPackInterval 35584 256 = word35584_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval35584,
    show 35584 + 128 = 35712 from rfl, interval35712, word35584_256]

/-- Pack consecutive certified intervals in one word. -/
private def word35328_512 : ℕ :=
  word35328_256 + (2 ^ 128) ^ 256 * word35584_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval35328_512 : refinedPackInterval 35328 512 = word35328_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval35328_256,
    show 35328 + 256 = 35584 from rfl, interval35584_256, word35328_512]

/-- Pack consecutive certified intervals in one word. -/
private def word34816_1024 : ℕ :=
  word34816_512 + (2 ^ 128) ^ 512 * word35328_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval34816_1024 : refinedPackInterval 34816 1024 = word34816_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval34816_512,
    show 34816 + 512 = 35328 from rfl, interval35328_512, word34816_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord34816 : ℕ :=
  word34816_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_34816 : refinedPackInterval 34816 1024 = cubicWord34816 :=
  interval34816_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
