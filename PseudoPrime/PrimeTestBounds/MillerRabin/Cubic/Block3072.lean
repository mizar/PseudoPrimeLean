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

/-! # Packed cubic spline interval beginning at 3072 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 3073. -/
private def word3072 : ℕ :=
  eval% refinedCubicLoopPiece 3072 128 23

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3072 : refinedPackInterval 3072 128 = word3072 := by
  rw [refined_cubic_interval_eq (piece := 23) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3201. -/
private def word3200 : ℕ :=
  eval% refinedCubicLoopPiece 3200 128 24

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3200 : refinedPackInterval 3200 128 = word3200 := by
  rw [refined_cubic_interval_eq (piece := 24) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3329. -/
private def word3328 : ℕ :=
  eval% refinedCubicLoopPiece 3328 128 25

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3328 : refinedPackInterval 3328 128 = word3328 := by
  rw [refined_cubic_interval_eq (piece := 25) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3457. -/
private def word3456 : ℕ :=
  eval% refinedCubicLoopPiece 3456 128 26

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3456 : refinedPackInterval 3456 128 = word3456 := by
  rw [refined_cubic_interval_eq (piece := 26) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3585. -/
private def word3584 : ℕ :=
  eval% refinedCubicLoopPiece 3584 128 27

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3584 : refinedPackInterval 3584 128 = word3584 := by
  rw [refined_cubic_interval_eq (piece := 27) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3713. -/
private def word3712 : ℕ :=
  eval% refinedCubicLoopPiece 3712 128 28

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3712 : refinedPackInterval 3712 128 = word3712 := by
  rw [refined_cubic_interval_eq (piece := 28) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3841. -/
private def word3840 : ℕ :=
  eval% refinedCubicLoopPiece 3840 128 29

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3840 : refinedPackInterval 3840 128 = word3840 := by
  rw [refined_cubic_interval_eq (piece := 29) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 3969. -/
private def word3968 : ℕ :=
  eval% refinedCubicLoopPiece 3968 128 30

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval3968 : refinedPackInterval 3968 128 = word3968 := by
  rw [refined_cubic_interval_eq (piece := 30) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word3072_256 : ℕ :=
  word3072 + (2 ^ 128) ^ 128 * word3200

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3072_256 : refinedPackInterval 3072 256 = word3072_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval3072,
    show 3072 + 128 = 3200 from rfl, interval3200, word3072_256]

/-- Pack consecutive certified intervals in one word. -/
private def word3328_256 : ℕ :=
  word3328 + (2 ^ 128) ^ 128 * word3456

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3328_256 : refinedPackInterval 3328 256 = word3328_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval3328,
    show 3328 + 128 = 3456 from rfl, interval3456, word3328_256]

/-- Pack consecutive certified intervals in one word. -/
private def word3072_512 : ℕ :=
  word3072_256 + (2 ^ 128) ^ 256 * word3328_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3072_512 : refinedPackInterval 3072 512 = word3072_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval3072_256,
    show 3072 + 256 = 3328 from rfl, interval3328_256, word3072_512]

/-- Pack consecutive certified intervals in one word. -/
private def word3584_256 : ℕ :=
  word3584 + (2 ^ 128) ^ 128 * word3712

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3584_256 : refinedPackInterval 3584 256 = word3584_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval3584,
    show 3584 + 128 = 3712 from rfl, interval3712, word3584_256]

/-- Pack consecutive certified intervals in one word. -/
private def word3840_256 : ℕ :=
  word3840 + (2 ^ 128) ^ 128 * word3968

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3840_256 : refinedPackInterval 3840 256 = word3840_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval3840,
    show 3840 + 128 = 3968 from rfl, interval3968, word3840_256]

/-- Pack consecutive certified intervals in one word. -/
private def word3584_512 : ℕ :=
  word3584_256 + (2 ^ 128) ^ 256 * word3840_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3584_512 : refinedPackInterval 3584 512 = word3584_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval3584_256,
    show 3584 + 256 = 3840 from rfl, interval3840_256, word3584_512]

/-- Pack consecutive certified intervals in one word. -/
private def word3072_1024 : ℕ :=
  word3072_512 + (2 ^ 128) ^ 512 * word3584_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval3072_1024 : refinedPackInterval 3072 1024 = word3072_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval3072_512,
    show 3072 + 512 = 3584 from rfl, interval3584_512, word3072_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord3072 : ℕ :=
  word3072_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_3072 : refinedPackInterval 3072 1024 = cubicWord3072 :=
  interval3072_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
