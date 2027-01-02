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

/-! # Packed cubic spline interval beginning at 26624 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 26625. -/
private def word26624 : ℕ :=
  eval% refinedCubicLoopPiece 26624 128 207

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26624 : refinedPackInterval 26624 128 = word26624 := by
  rw [refined_cubic_interval_eq (piece := 207) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26753. -/
private def word26752 : ℕ :=
  eval% refinedCubicLoopPiece 26752 128 208

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26752 : refinedPackInterval 26752 128 = word26752 := by
  rw [refined_cubic_interval_eq (piece := 208) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 26881. -/
private def word26880 : ℕ :=
  eval% refinedCubicLoopPiece 26880 128 209

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval26880 : refinedPackInterval 26880 128 = word26880 := by
  rw [refined_cubic_interval_eq (piece := 209) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27009. -/
private def word27008 : ℕ :=
  eval% refinedCubicLoopPiece 27008 128 210

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27008 : refinedPackInterval 27008 128 = word27008 := by
  rw [refined_cubic_interval_eq (piece := 210) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27137. -/
private def word27136 : ℕ :=
  eval% refinedCubicLoopPiece 27136 128 211

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27136 : refinedPackInterval 27136 128 = word27136 := by
  rw [refined_cubic_interval_eq (piece := 211) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27265. -/
private def word27264 : ℕ :=
  eval% refinedCubicLoopPiece 27264 128 212

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27264 : refinedPackInterval 27264 128 = word27264 := by
  rw [refined_cubic_interval_eq (piece := 212) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27393. -/
private def word27392 : ℕ :=
  eval% refinedCubicLoopPiece 27392 128 213

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27392 : refinedPackInterval 27392 128 = word27392 := by
  rw [refined_cubic_interval_eq (piece := 213) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 27521. -/
private def word27520 : ℕ :=
  eval% refinedCubicLoopPiece 27520 128 214

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval27520 : refinedPackInterval 27520 128 = word27520 := by
  rw [refined_cubic_interval_eq (piece := 214) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word26624_256 : ℕ :=
  word26624 + (2 ^ 128) ^ 128 * word26752

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26624_256 : refinedPackInterval 26624 256 = word26624_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval26624,
    show 26624 + 128 = 26752 from rfl, interval26752, word26624_256]

/-- Pack consecutive certified intervals in one word. -/
private def word26880_256 : ℕ :=
  word26880 + (2 ^ 128) ^ 128 * word27008

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26880_256 : refinedPackInterval 26880 256 = word26880_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval26880,
    show 26880 + 128 = 27008 from rfl, interval27008, word26880_256]

/-- Pack consecutive certified intervals in one word. -/
private def word26624_512 : ℕ :=
  word26624_256 + (2 ^ 128) ^ 256 * word26880_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26624_512 : refinedPackInterval 26624 512 = word26624_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval26624_256,
    show 26624 + 256 = 26880 from rfl, interval26880_256, word26624_512]

/-- Pack consecutive certified intervals in one word. -/
private def word27136_256 : ℕ :=
  word27136 + (2 ^ 128) ^ 128 * word27264

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27136_256 : refinedPackInterval 27136 256 = word27136_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval27136,
    show 27136 + 128 = 27264 from rfl, interval27264, word27136_256]

/-- Pack consecutive certified intervals in one word. -/
private def word27392_256 : ℕ :=
  word27392 + (2 ^ 128) ^ 128 * word27520

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27392_256 : refinedPackInterval 27392 256 = word27392_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval27392,
    show 27392 + 128 = 27520 from rfl, interval27520, word27392_256]

/-- Pack consecutive certified intervals in one word. -/
private def word27136_512 : ℕ :=
  word27136_256 + (2 ^ 128) ^ 256 * word27392_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval27136_512 : refinedPackInterval 27136 512 = word27136_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval27136_256,
    show 27136 + 256 = 27392 from rfl, interval27392_256, word27136_512]

/-- Pack consecutive certified intervals in one word. -/
private def word26624_1024 : ℕ :=
  word26624_512 + (2 ^ 128) ^ 512 * word27136_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval26624_1024 : refinedPackInterval 26624 1024 = word26624_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval26624_512,
    show 26624 + 512 = 27136 from rfl, interval27136_512, word26624_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord26624 : ℕ :=
  word26624_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_26624 : refinedPackInterval 26624 1024 = cubicWord26624 :=
  interval26624_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
