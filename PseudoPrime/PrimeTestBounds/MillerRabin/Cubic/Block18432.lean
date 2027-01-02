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

/-! # Packed cubic spline interval beginning at 18432 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 18433. -/
private def word18432 : ℕ :=
  eval% refinedCubicLoopPiece 18432 128 143

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18432 : refinedPackInterval 18432 128 = word18432 := by
  rw [refined_cubic_interval_eq (piece := 143) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18561. -/
private def word18560 : ℕ :=
  eval% refinedCubicLoopPiece 18560 128 144

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18560 : refinedPackInterval 18560 128 = word18560 := by
  rw [refined_cubic_interval_eq (piece := 144) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18689. -/
private def word18688 : ℕ :=
  eval% refinedCubicLoopPiece 18688 128 145

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18688 : refinedPackInterval 18688 128 = word18688 := by
  rw [refined_cubic_interval_eq (piece := 145) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18817. -/
private def word18816 : ℕ :=
  eval% refinedCubicLoopPiece 18816 128 146

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18816 : refinedPackInterval 18816 128 = word18816 := by
  rw [refined_cubic_interval_eq (piece := 146) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18945. -/
private def word18944 : ℕ :=
  eval% refinedCubicLoopPiece 18944 128 147

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18944 : refinedPackInterval 18944 128 = word18944 := by
  rw [refined_cubic_interval_eq (piece := 147) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19073. -/
private def word19072 : ℕ :=
  eval% refinedCubicLoopPiece 19072 128 148

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19072 : refinedPackInterval 19072 128 = word19072 := by
  rw [refined_cubic_interval_eq (piece := 148) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19201. -/
private def word19200 : ℕ :=
  eval% refinedCubicLoopPiece 19200 128 149

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19200 : refinedPackInterval 19200 128 = word19200 := by
  rw [refined_cubic_interval_eq (piece := 149) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 19329. -/
private def word19328 : ℕ :=
  eval% refinedCubicLoopPiece 19328 128 150

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval19328 : refinedPackInterval 19328 128 = word19328 := by
  rw [refined_cubic_interval_eq (piece := 150) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word18432_256 : ℕ :=
  word18432 + (2 ^ 128) ^ 128 * word18560

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18432_256 : refinedPackInterval 18432 256 = word18432_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval18432,
    show 18432 + 128 = 18560 from rfl, interval18560, word18432_256]

/-- Pack consecutive certified intervals in one word. -/
private def word18688_256 : ℕ :=
  word18688 + (2 ^ 128) ^ 128 * word18816

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18688_256 : refinedPackInterval 18688 256 = word18688_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval18688,
    show 18688 + 128 = 18816 from rfl, interval18816, word18688_256]

/-- Pack consecutive certified intervals in one word. -/
private def word18432_512 : ℕ :=
  word18432_256 + (2 ^ 128) ^ 256 * word18688_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18432_512 : refinedPackInterval 18432 512 = word18432_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval18432_256,
    show 18432 + 256 = 18688 from rfl, interval18688_256, word18432_512]

/-- Pack consecutive certified intervals in one word. -/
private def word18944_256 : ℕ :=
  word18944 + (2 ^ 128) ^ 128 * word19072

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18944_256 : refinedPackInterval 18944 256 = word18944_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval18944,
    show 18944 + 128 = 19072 from rfl, interval19072, word18944_256]

/-- Pack consecutive certified intervals in one word. -/
private def word19200_256 : ℕ :=
  word19200 + (2 ^ 128) ^ 128 * word19328

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval19200_256 : refinedPackInterval 19200 256 = word19200_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval19200,
    show 19200 + 128 = 19328 from rfl, interval19328, word19200_256]

/-- Pack consecutive certified intervals in one word. -/
private def word18944_512 : ℕ :=
  word18944_256 + (2 ^ 128) ^ 256 * word19200_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18944_512 : refinedPackInterval 18944 512 = word18944_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval18944_256,
    show 18944 + 256 = 19200 from rfl, interval19200_256, word18944_512]

/-- Pack consecutive certified intervals in one word. -/
private def word18432_1024 : ℕ :=
  word18432_512 + (2 ^ 128) ^ 512 * word18944_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18432_1024 : refinedPackInterval 18432 1024 = word18432_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval18432_512,
    show 18432 + 512 = 18944 from rfl, interval18944_512, word18432_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord18432 : ℕ :=
  word18432_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_18432 : refinedPackInterval 18432 1024 = cubicWord18432 :=
  interval18432_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
