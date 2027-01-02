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

/-! # Packed cubic spline interval beginning at 38912 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 38913. -/
private def word38912 : ℕ :=
  eval% refinedCubicLoopPiece 38912 128 303

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval38912 : refinedPackInterval 38912 128 = word38912 := by
  rw [refined_cubic_interval_eq (piece := 303) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39041. -/
private def word39040 : ℕ :=
  eval% refinedCubicLoopPiece 39040 128 304

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39040 : refinedPackInterval 39040 128 = word39040 := by
  rw [refined_cubic_interval_eq (piece := 304) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39169. -/
private def word39168 : ℕ :=
  eval% refinedCubicLoopPiece 39168 128 305

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39168 : refinedPackInterval 39168 128 = word39168 := by
  rw [refined_cubic_interval_eq (piece := 305) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39297. -/
private def word39296 : ℕ :=
  eval% refinedCubicLoopPiece 39296 128 306

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39296 : refinedPackInterval 39296 128 = word39296 := by
  rw [refined_cubic_interval_eq (piece := 306) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39425. -/
private def word39424 : ℕ :=
  eval% refinedCubicLoopPiece 39424 128 307

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39424 : refinedPackInterval 39424 128 = word39424 := by
  rw [refined_cubic_interval_eq (piece := 307) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39553. -/
private def word39552 : ℕ :=
  eval% refinedCubicLoopPiece 39552 128 308

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39552 : refinedPackInterval 39552 128 = word39552 := by
  rw [refined_cubic_interval_eq (piece := 308) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39681. -/
private def word39680 : ℕ :=
  eval% refinedCubicLoopPiece 39680 128 309

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39680 : refinedPackInterval 39680 128 = word39680 := by
  rw [refined_cubic_interval_eq (piece := 309) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 39809. -/
private def word39808 : ℕ :=
  eval% refinedCubicLoopPiece 39808 128 310

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval39808 : refinedPackInterval 39808 128 = word39808 := by
  rw [refined_cubic_interval_eq (piece := 310) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word38912_256 : ℕ :=
  word38912 + (2 ^ 128) ^ 128 * word39040

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38912_256 : refinedPackInterval 38912 256 = word38912_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval38912,
    show 38912 + 128 = 39040 from rfl, interval39040, word38912_256]

/-- Pack consecutive certified intervals in one word. -/
private def word39168_256 : ℕ :=
  word39168 + (2 ^ 128) ^ 128 * word39296

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39168_256 : refinedPackInterval 39168 256 = word39168_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval39168,
    show 39168 + 128 = 39296 from rfl, interval39296, word39168_256]

/-- Pack consecutive certified intervals in one word. -/
private def word38912_512 : ℕ :=
  word38912_256 + (2 ^ 128) ^ 256 * word39168_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38912_512 : refinedPackInterval 38912 512 = word38912_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval38912_256,
    show 38912 + 256 = 39168 from rfl, interval39168_256, word38912_512]

/-- Pack consecutive certified intervals in one word. -/
private def word39424_256 : ℕ :=
  word39424 + (2 ^ 128) ^ 128 * word39552

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39424_256 : refinedPackInterval 39424 256 = word39424_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval39424,
    show 39424 + 128 = 39552 from rfl, interval39552, word39424_256]

/-- Pack consecutive certified intervals in one word. -/
private def word39680_256 : ℕ :=
  word39680 + (2 ^ 128) ^ 128 * word39808

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39680_256 : refinedPackInterval 39680 256 = word39680_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval39680,
    show 39680 + 128 = 39808 from rfl, interval39808, word39680_256]

/-- Pack consecutive certified intervals in one word. -/
private def word39424_512 : ℕ :=
  word39424_256 + (2 ^ 128) ^ 256 * word39680_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval39424_512 : refinedPackInterval 39424 512 = word39424_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval39424_256,
    show 39424 + 256 = 39680 from rfl, interval39680_256, word39424_512]

/-- Pack consecutive certified intervals in one word. -/
private def word38912_1024 : ℕ :=
  word38912_512 + (2 ^ 128) ^ 512 * word39424_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval38912_1024 : refinedPackInterval 38912 1024 = word38912_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval38912_512,
    show 38912 + 512 = 39424 from rfl, interval39424_512, word38912_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord38912 : ℕ :=
  word38912_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_38912 : refinedPackInterval 38912 1024 = cubicWord38912 :=
  interval38912_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
