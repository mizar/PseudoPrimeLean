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

/-! # Packed cubic spline interval beginning at 4096 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 4097. -/
private def word4096 : ℕ :=
  eval% refinedCubicLoopPiece 4096 128 31

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4096 : refinedPackInterval 4096 128 = word4096 := by
  rw [refined_cubic_interval_eq (piece := 31) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4225. -/
private def word4224 : ℕ :=
  eval% refinedCubicLoopPiece 4224 128 32

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4224 : refinedPackInterval 4224 128 = word4224 := by
  rw [refined_cubic_interval_eq (piece := 32) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4353. -/
private def word4352 : ℕ :=
  eval% refinedCubicLoopPiece 4352 128 33

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4352 : refinedPackInterval 4352 128 = word4352 := by
  rw [refined_cubic_interval_eq (piece := 33) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4481. -/
private def word4480 : ℕ :=
  eval% refinedCubicLoopPiece 4480 128 34

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4480 : refinedPackInterval 4480 128 = word4480 := by
  rw [refined_cubic_interval_eq (piece := 34) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4609. -/
private def word4608 : ℕ :=
  eval% refinedCubicLoopPiece 4608 128 35

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4608 : refinedPackInterval 4608 128 = word4608 := by
  rw [refined_cubic_interval_eq (piece := 35) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4737. -/
private def word4736 : ℕ :=
  eval% refinedCubicLoopPiece 4736 128 36

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4736 : refinedPackInterval 4736 128 = word4736 := by
  rw [refined_cubic_interval_eq (piece := 36) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4865. -/
private def word4864 : ℕ :=
  eval% refinedCubicLoopPiece 4864 128 37

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4864 : refinedPackInterval 4864 128 = word4864 := by
  rw [refined_cubic_interval_eq (piece := 37) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 4993. -/
private def word4992 : ℕ :=
  eval% refinedCubicLoopPiece 4992 128 38

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval4992 : refinedPackInterval 4992 128 = word4992 := by
  rw [refined_cubic_interval_eq (piece := 38) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word4096_256 : ℕ :=
  word4096 + (2 ^ 128) ^ 128 * word4224

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4096_256 : refinedPackInterval 4096 256 = word4096_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval4096,
    show 4096 + 128 = 4224 from rfl, interval4224, word4096_256]

/-- Pack consecutive certified intervals in one word. -/
private def word4352_256 : ℕ :=
  word4352 + (2 ^ 128) ^ 128 * word4480

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4352_256 : refinedPackInterval 4352 256 = word4352_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval4352,
    show 4352 + 128 = 4480 from rfl, interval4480, word4352_256]

/-- Pack consecutive certified intervals in one word. -/
private def word4096_512 : ℕ :=
  word4096_256 + (2 ^ 128) ^ 256 * word4352_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4096_512 : refinedPackInterval 4096 512 = word4096_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval4096_256,
    show 4096 + 256 = 4352 from rfl, interval4352_256, word4096_512]

/-- Pack consecutive certified intervals in one word. -/
private def word4608_256 : ℕ :=
  word4608 + (2 ^ 128) ^ 128 * word4736

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4608_256 : refinedPackInterval 4608 256 = word4608_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval4608,
    show 4608 + 128 = 4736 from rfl, interval4736, word4608_256]

/-- Pack consecutive certified intervals in one word. -/
private def word4864_256 : ℕ :=
  word4864 + (2 ^ 128) ^ 128 * word4992

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4864_256 : refinedPackInterval 4864 256 = word4864_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval4864,
    show 4864 + 128 = 4992 from rfl, interval4992, word4864_256]

/-- Pack consecutive certified intervals in one word. -/
private def word4608_512 : ℕ :=
  word4608_256 + (2 ^ 128) ^ 256 * word4864_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4608_512 : refinedPackInterval 4608 512 = word4608_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval4608_256,
    show 4608 + 256 = 4864 from rfl, interval4864_256, word4608_512]

/-- Pack consecutive certified intervals in one word. -/
private def word4096_1024 : ℕ :=
  word4096_512 + (2 ^ 128) ^ 512 * word4608_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval4096_1024 : refinedPackInterval 4096 1024 = word4096_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval4096_512,
    show 4096 + 512 = 4608 from rfl, interval4608_512, word4096_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord4096 : ℕ :=
  word4096_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_4096 : refinedPackInterval 4096 1024 = cubicWord4096 :=
  interval4096_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
