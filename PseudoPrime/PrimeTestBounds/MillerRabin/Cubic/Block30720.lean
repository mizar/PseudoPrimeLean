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

/-! # Packed cubic spline interval beginning at 30720 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 30721. -/
private def word30720 : ℕ :=
  eval% refinedCubicLoopPiece 30720 128 239

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30720 : refinedPackInterval 30720 128 = word30720 := by
  rw [refined_cubic_interval_eq (piece := 239) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30849. -/
private def word30848 : ℕ :=
  eval% refinedCubicLoopPiece 30848 128 240

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30848 : refinedPackInterval 30848 128 = word30848 := by
  rw [refined_cubic_interval_eq (piece := 240) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 30977. -/
private def word30976 : ℕ :=
  eval% refinedCubicLoopPiece 30976 128 241

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval30976 : refinedPackInterval 30976 128 = word30976 := by
  rw [refined_cubic_interval_eq (piece := 241) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31105. -/
private def word31104 : ℕ :=
  eval% refinedCubicLoopPiece 31104 128 242

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31104 : refinedPackInterval 31104 128 = word31104 := by
  rw [refined_cubic_interval_eq (piece := 242) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31233. -/
private def word31232 : ℕ :=
  eval% refinedCubicLoopPiece 31232 128 243

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31232 : refinedPackInterval 31232 128 = word31232 := by
  rw [refined_cubic_interval_eq (piece := 243) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31361. -/
private def word31360 : ℕ :=
  eval% refinedCubicLoopPiece 31360 128 244

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31360 : refinedPackInterval 31360 128 = word31360 := by
  rw [refined_cubic_interval_eq (piece := 244) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31489. -/
private def word31488 : ℕ :=
  eval% refinedCubicLoopPiece 31488 128 245

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31488 : refinedPackInterval 31488 128 = word31488 := by
  rw [refined_cubic_interval_eq (piece := 245) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31617. -/
private def word31616 : ℕ :=
  eval% refinedCubicLoopPiece 31616 128 246

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31616 : refinedPackInterval 31616 128 = word31616 := by
  rw [refined_cubic_interval_eq (piece := 246) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word30720_256 : ℕ :=
  word30720 + (2 ^ 128) ^ 128 * word30848

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30720_256 : refinedPackInterval 30720 256 = word30720_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval30720,
    show 30720 + 128 = 30848 from rfl, interval30848, word30720_256]

/-- Pack consecutive certified intervals in one word. -/
private def word30976_256 : ℕ :=
  word30976 + (2 ^ 128) ^ 128 * word31104

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30976_256 : refinedPackInterval 30976 256 = word30976_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval30976,
    show 30976 + 128 = 31104 from rfl, interval31104, word30976_256]

/-- Pack consecutive certified intervals in one word. -/
private def word30720_512 : ℕ :=
  word30720_256 + (2 ^ 128) ^ 256 * word30976_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30720_512 : refinedPackInterval 30720 512 = word30720_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval30720_256,
    show 30720 + 256 = 30976 from rfl, interval30976_256, word30720_512]

/-- Pack consecutive certified intervals in one word. -/
private def word31232_256 : ℕ :=
  word31232 + (2 ^ 128) ^ 128 * word31360

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31232_256 : refinedPackInterval 31232 256 = word31232_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval31232,
    show 31232 + 128 = 31360 from rfl, interval31360, word31232_256]

/-- Pack consecutive certified intervals in one word. -/
private def word31488_256 : ℕ :=
  word31488 + (2 ^ 128) ^ 128 * word31616

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31488_256 : refinedPackInterval 31488 256 = word31488_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval31488,
    show 31488 + 128 = 31616 from rfl, interval31616, word31488_256]

/-- Pack consecutive certified intervals in one word. -/
private def word31232_512 : ℕ :=
  word31232_256 + (2 ^ 128) ^ 256 * word31488_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31232_512 : refinedPackInterval 31232 512 = word31232_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval31232_256,
    show 31232 + 256 = 31488 from rfl, interval31488_256, word31232_512]

/-- Pack consecutive certified intervals in one word. -/
private def word30720_1024 : ℕ :=
  word30720_512 + (2 ^ 128) ^ 512 * word31232_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval30720_1024 : refinedPackInterval 30720 1024 = word30720_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval30720_512,
    show 30720 + 512 = 31232 from rfl, interval31232_512, word30720_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord30720 : ℕ :=
  word30720_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_30720 : refinedPackInterval 30720 1024 = cubicWord30720 :=
  interval30720_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
