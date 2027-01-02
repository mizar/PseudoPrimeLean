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

/-! # Packed cubic spline interval beginning at 11264 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 11265. -/
private def word11264 : ℕ :=
  eval% refinedCubicLoopPiece 11264 128 87

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11264 : refinedPackInterval 11264 128 = word11264 := by
  rw [refined_cubic_interval_eq (piece := 87) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11393. -/
private def word11392 : ℕ :=
  eval% refinedCubicLoopPiece 11392 128 88

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11392 : refinedPackInterval 11392 128 = word11392 := by
  rw [refined_cubic_interval_eq (piece := 88) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11521. -/
private def word11520 : ℕ :=
  eval% refinedCubicLoopPiece 11520 128 89

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11520 : refinedPackInterval 11520 128 = word11520 := by
  rw [refined_cubic_interval_eq (piece := 89) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11649. -/
private def word11648 : ℕ :=
  eval% refinedCubicLoopPiece 11648 128 90

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11648 : refinedPackInterval 11648 128 = word11648 := by
  rw [refined_cubic_interval_eq (piece := 90) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11777. -/
private def word11776 : ℕ :=
  eval% refinedCubicLoopPiece 11776 128 91

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11776 : refinedPackInterval 11776 128 = word11776 := by
  rw [refined_cubic_interval_eq (piece := 91) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11905. -/
private def word11904 : ℕ :=
  eval% refinedCubicLoopPiece 11904 128 92

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11904 : refinedPackInterval 11904 128 = word11904 := by
  rw [refined_cubic_interval_eq (piece := 92) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12033. -/
private def word12032 : ℕ :=
  eval% refinedCubicLoopPiece 12032 128 93

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12032 : refinedPackInterval 12032 128 = word12032 := by
  rw [refined_cubic_interval_eq (piece := 93) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 12161. -/
private def word12160 : ℕ :=
  eval% refinedCubicLoopPiece 12160 128 94

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval12160 : refinedPackInterval 12160 128 = word12160 := by
  rw [refined_cubic_interval_eq (piece := 94) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word11264_256 : ℕ :=
  word11264 + (2 ^ 128) ^ 128 * word11392

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11264_256 : refinedPackInterval 11264 256 = word11264_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval11264,
    show 11264 + 128 = 11392 from rfl, interval11392, word11264_256]

/-- Pack consecutive certified intervals in one word. -/
private def word11520_256 : ℕ :=
  word11520 + (2 ^ 128) ^ 128 * word11648

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11520_256 : refinedPackInterval 11520 256 = word11520_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval11520,
    show 11520 + 128 = 11648 from rfl, interval11648, word11520_256]

/-- Pack consecutive certified intervals in one word. -/
private def word11264_512 : ℕ :=
  word11264_256 + (2 ^ 128) ^ 256 * word11520_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11264_512 : refinedPackInterval 11264 512 = word11264_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval11264_256,
    show 11264 + 256 = 11520 from rfl, interval11520_256, word11264_512]

/-- Pack consecutive certified intervals in one word. -/
private def word11776_256 : ℕ :=
  word11776 + (2 ^ 128) ^ 128 * word11904

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11776_256 : refinedPackInterval 11776 256 = word11776_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval11776,
    show 11776 + 128 = 11904 from rfl, interval11904, word11776_256]

/-- Pack consecutive certified intervals in one word. -/
private def word12032_256 : ℕ :=
  word12032 + (2 ^ 128) ^ 128 * word12160

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval12032_256 : refinedPackInterval 12032 256 = word12032_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval12032,
    show 12032 + 128 = 12160 from rfl, interval12160, word12032_256]

/-- Pack consecutive certified intervals in one word. -/
private def word11776_512 : ℕ :=
  word11776_256 + (2 ^ 128) ^ 256 * word12032_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11776_512 : refinedPackInterval 11776 512 = word11776_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval11776_256,
    show 11776 + 256 = 12032 from rfl, interval12032_256, word11776_512]

/-- Pack consecutive certified intervals in one word. -/
private def word11264_1024 : ℕ :=
  word11264_512 + (2 ^ 128) ^ 512 * word11776_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11264_1024 : refinedPackInterval 11264 1024 = word11264_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval11264_512,
    show 11264 + 512 = 11776 from rfl, interval11776_512, word11264_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord11264 : ℕ :=
  word11264_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_11264 : refinedPackInterval 11264 1024 = cubicWord11264 :=
  interval11264_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
