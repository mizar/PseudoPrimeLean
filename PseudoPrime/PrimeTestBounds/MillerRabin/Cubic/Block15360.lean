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

/-! # Packed cubic spline interval beginning at 15360 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 15361. -/
private def word15360 : ℕ :=
  eval% refinedCubicLoopPiece 15360 128 119

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15360 : refinedPackInterval 15360 128 = word15360 := by
  rw [refined_cubic_interval_eq (piece := 119) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15489. -/
private def word15488 : ℕ :=
  eval% refinedCubicLoopPiece 15488 128 120

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15488 : refinedPackInterval 15488 128 = word15488 := by
  rw [refined_cubic_interval_eq (piece := 120) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15617. -/
private def word15616 : ℕ :=
  eval% refinedCubicLoopPiece 15616 128 121

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15616 : refinedPackInterval 15616 128 = word15616 := by
  rw [refined_cubic_interval_eq (piece := 121) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15745. -/
private def word15744 : ℕ :=
  eval% refinedCubicLoopPiece 15744 128 122

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15744 : refinedPackInterval 15744 128 = word15744 := by
  rw [refined_cubic_interval_eq (piece := 122) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15873. -/
private def word15872 : ℕ :=
  eval% refinedCubicLoopPiece 15872 128 123

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15872 : refinedPackInterval 15872 128 = word15872 := by
  rw [refined_cubic_interval_eq (piece := 123) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16001. -/
private def word16000 : ℕ :=
  eval% refinedCubicLoopPiece 16000 128 124

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16000 : refinedPackInterval 16000 128 = word16000 := by
  rw [refined_cubic_interval_eq (piece := 124) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16129. -/
private def word16128 : ℕ :=
  eval% refinedCubicLoopPiece 16128 128 125

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16128 : refinedPackInterval 16128 128 = word16128 := by
  rw [refined_cubic_interval_eq (piece := 125) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 16257. -/
private def word16256 : ℕ :=
  eval% refinedCubicLoopPiece 16256 128 126

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval16256 : refinedPackInterval 16256 128 = word16256 := by
  rw [refined_cubic_interval_eq (piece := 126) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word15360_256 : ℕ :=
  word15360 + (2 ^ 128) ^ 128 * word15488

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15360_256 : refinedPackInterval 15360 256 = word15360_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval15360,
    show 15360 + 128 = 15488 from rfl, interval15488, word15360_256]

/-- Pack consecutive certified intervals in one word. -/
private def word15616_256 : ℕ :=
  word15616 + (2 ^ 128) ^ 128 * word15744

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15616_256 : refinedPackInterval 15616 256 = word15616_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval15616,
    show 15616 + 128 = 15744 from rfl, interval15744, word15616_256]

/-- Pack consecutive certified intervals in one word. -/
private def word15360_512 : ℕ :=
  word15360_256 + (2 ^ 128) ^ 256 * word15616_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15360_512 : refinedPackInterval 15360 512 = word15360_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval15360_256,
    show 15360 + 256 = 15616 from rfl, interval15616_256, word15360_512]

/-- Pack consecutive certified intervals in one word. -/
private def word15872_256 : ℕ :=
  word15872 + (2 ^ 128) ^ 128 * word16000

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15872_256 : refinedPackInterval 15872 256 = word15872_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval15872,
    show 15872 + 128 = 16000 from rfl, interval16000, word15872_256]

/-- Pack consecutive certified intervals in one word. -/
private def word16128_256 : ℕ :=
  word16128 + (2 ^ 128) ^ 128 * word16256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval16128_256 : refinedPackInterval 16128 256 = word16128_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval16128,
    show 16128 + 128 = 16256 from rfl, interval16256, word16128_256]

/-- Pack consecutive certified intervals in one word. -/
private def word15872_512 : ℕ :=
  word15872_256 + (2 ^ 128) ^ 256 * word16128_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15872_512 : refinedPackInterval 15872 512 = word15872_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval15872_256,
    show 15872 + 256 = 16128 from rfl, interval16128_256, word15872_512]

/-- Pack consecutive certified intervals in one word. -/
private def word15360_1024 : ℕ :=
  word15360_512 + (2 ^ 128) ^ 512 * word15872_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15360_1024 : refinedPackInterval 15360 1024 = word15360_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval15360_512,
    show 15360 + 512 = 15872 from rfl, interval15872_512, word15360_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord15360 : ℕ :=
  word15360_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_15360 : refinedPackInterval 15360 1024 = cubicWord15360 :=
  interval15360_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
