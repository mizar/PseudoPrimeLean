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

/-! # Packed cubic spline interval beginning at 19456 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 19457. -/
private def word19456 : ℕ :=
  eval% refinedCubicLoopPiece 19456 128 151

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19456 : refinedPackInterval 19456 128 = word19456 := by
  rw [refined_cubic_interval_eq (piece := 151) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19585. -/
private def word19584 : ℕ :=
  eval% refinedCubicLoopPiece 19584 128 152

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19584 : refinedPackInterval 19584 128 = word19584 := by
  rw [refined_cubic_interval_eq (piece := 152) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19713. -/
private def word19712 : ℕ :=
  eval% refinedCubicLoopPiece 19712 128 153

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19712 : refinedPackInterval 19712 128 = word19712 := by
  rw [refined_cubic_interval_eq (piece := 153) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19841. -/
private def word19840 : ℕ :=
  eval% refinedCubicLoopPiece 19840 128 154

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19840 : refinedPackInterval 19840 128 = word19840 := by
  rw [refined_cubic_interval_eq (piece := 154) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19969. -/
private def word19968 : ℕ :=
  eval% refinedCubicLoopPiece 19968 128 155

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19968 : refinedPackInterval 19968 128 = word19968 := by
  rw [refined_cubic_interval_eq (piece := 155) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20097. -/
private def word20096 : ℕ :=
  eval% refinedCubicLoopPiece 20096 128 156

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20096 : refinedPackInterval 20096 128 = word20096 := by
  rw [refined_cubic_interval_eq (piece := 156) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20225. -/
private def word20224 : ℕ :=
  eval% refinedCubicLoopPiece 20224 128 157

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20224 : refinedPackInterval 20224 128 = word20224 := by
  rw [refined_cubic_interval_eq (piece := 157) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20353. -/
private def word20352 : ℕ :=
  eval% refinedCubicLoopPiece 20352 128 158

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20352 : refinedPackInterval 20352 128 = word20352 := by
  rw [refined_cubic_interval_eq (piece := 158) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word19456_256 : ℕ :=
  word19456 + (2 ^ 128) ^ 128 * word19584

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19456_256 : refinedPackInterval 19456 256 = word19456_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval19456,
    show 19456 + 128 = 19584 from rfl, interval19584, word19456_256]

/-- Pack consecutive certified intervals in one word. -/
private def word19712_256 : ℕ :=
  word19712 + (2 ^ 128) ^ 128 * word19840

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19712_256 : refinedPackInterval 19712 256 = word19712_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval19712,
    show 19712 + 128 = 19840 from rfl, interval19840, word19712_256]

/-- Pack consecutive certified intervals in one word. -/
private def word19456_512 : ℕ :=
  word19456_256 + (2 ^ 128) ^ 256 * word19712_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19456_512 : refinedPackInterval 19456 512 = word19456_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval19456_256,
    show 19456 + 256 = 19712 from rfl, interval19712_256, word19456_512]

/-- Pack consecutive certified intervals in one word. -/
private def word19968_256 : ℕ :=
  word19968 + (2 ^ 128) ^ 128 * word20096

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19968_256 : refinedPackInterval 19968 256 = word19968_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval19968,
    show 19968 + 128 = 20096 from rfl, interval20096, word19968_256]

/-- Pack consecutive certified intervals in one word. -/
private def word20224_256 : ℕ :=
  word20224 + (2 ^ 128) ^ 128 * word20352

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20224_256 : refinedPackInterval 20224 256 = word20224_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval20224,
    show 20224 + 128 = 20352 from rfl, interval20352, word20224_256]

/-- Pack consecutive certified intervals in one word. -/
private def word19968_512 : ℕ :=
  word19968_256 + (2 ^ 128) ^ 256 * word20224_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19968_512 : refinedPackInterval 19968 512 = word19968_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval19968_256,
    show 19968 + 256 = 20224 from rfl, interval20224_256, word19968_512]

/-- Pack consecutive certified intervals in one word. -/
private def word19456_1024 : ℕ :=
  word19456_512 + (2 ^ 128) ^ 512 * word19968_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19456_1024 : refinedPackInterval 19456 1024 = word19456_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval19456_512,
    show 19456 + 512 = 19968 from rfl, interval19968_512, word19456_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord19456 : ℕ :=
  word19456_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_19456 : refinedPackInterval 19456 1024 = cubicWord19456 :=
  interval19456_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
