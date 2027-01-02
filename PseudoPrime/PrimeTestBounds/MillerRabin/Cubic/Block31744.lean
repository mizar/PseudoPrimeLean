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

/-! # Packed cubic spline interval beginning at 31744 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 31745. -/
private def word31744 : ℕ :=
  eval% refinedCubicLoopPiece 31744 128 247

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31744 : refinedPackInterval 31744 128 = word31744 := by
  rw [refined_cubic_interval_eq (piece := 247) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 31873. -/
private def word31872 : ℕ :=
  eval% refinedCubicLoopPiece 31872 128 248

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval31872 : refinedPackInterval 31872 128 = word31872 := by
  rw [refined_cubic_interval_eq (piece := 248) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32001. -/
private def word32000 : ℕ :=
  eval% refinedCubicLoopPiece 32000 128 249

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32000 : refinedPackInterval 32000 128 = word32000 := by
  rw [refined_cubic_interval_eq (piece := 249) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32129. -/
private def word32128 : ℕ :=
  eval% refinedCubicLoopPiece 32128 128 250

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32128 : refinedPackInterval 32128 128 = word32128 := by
  rw [refined_cubic_interval_eq (piece := 250) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32257. -/
private def word32256 : ℕ :=
  eval% refinedCubicLoopPiece 32256 128 251

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32256 : refinedPackInterval 32256 128 = word32256 := by
  rw [refined_cubic_interval_eq (piece := 251) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32385. -/
private def word32384 : ℕ :=
  eval% refinedCubicLoopPiece 32384 128 252

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32384 : refinedPackInterval 32384 128 = word32384 := by
  rw [refined_cubic_interval_eq (piece := 252) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32513. -/
private def word32512 : ℕ :=
  eval% refinedCubicLoopPiece 32512 128 253

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32512 : refinedPackInterval 32512 128 = word32512 := by
  rw [refined_cubic_interval_eq (piece := 253) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32641. -/
private def word32640 : ℕ :=
  eval% refinedCubicLoopPiece 32640 128 254

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32640 : refinedPackInterval 32640 128 = word32640 := by
  rw [refined_cubic_interval_eq (piece := 254) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word31744_256 : ℕ :=
  word31744 + (2 ^ 128) ^ 128 * word31872

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31744_256 : refinedPackInterval 31744 256 = word31744_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval31744,
    show 31744 + 128 = 31872 from rfl, interval31872, word31744_256]

/-- Pack consecutive certified intervals in one word. -/
private def word32000_256 : ℕ :=
  word32000 + (2 ^ 128) ^ 128 * word32128

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32000_256 : refinedPackInterval 32000 256 = word32000_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval32000,
    show 32000 + 128 = 32128 from rfl, interval32128, word32000_256]

/-- Pack consecutive certified intervals in one word. -/
private def word31744_512 : ℕ :=
  word31744_256 + (2 ^ 128) ^ 256 * word32000_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31744_512 : refinedPackInterval 31744 512 = word31744_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval31744_256,
    show 31744 + 256 = 32000 from rfl, interval32000_256, word31744_512]

/-- Pack consecutive certified intervals in one word. -/
private def word32256_256 : ℕ :=
  word32256 + (2 ^ 128) ^ 128 * word32384

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32256_256 : refinedPackInterval 32256 256 = word32256_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval32256,
    show 32256 + 128 = 32384 from rfl, interval32384, word32256_256]

/-- Pack consecutive certified intervals in one word. -/
private def word32512_256 : ℕ :=
  word32512 + (2 ^ 128) ^ 128 * word32640

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32512_256 : refinedPackInterval 32512 256 = word32512_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval32512,
    show 32512 + 128 = 32640 from rfl, interval32640, word32512_256]

/-- Pack consecutive certified intervals in one word. -/
private def word32256_512 : ℕ :=
  word32256_256 + (2 ^ 128) ^ 256 * word32512_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32256_512 : refinedPackInterval 32256 512 = word32256_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval32256_256,
    show 32256 + 256 = 32512 from rfl, interval32512_256, word32256_512]

/-- Pack consecutive certified intervals in one word. -/
private def word31744_1024 : ℕ :=
  word31744_512 + (2 ^ 128) ^ 512 * word32256_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval31744_1024 : refinedPackInterval 31744 1024 = word31744_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval31744_512,
    show 31744 + 512 = 32256 from rfl, interval32256_512, word31744_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord31744 : ℕ :=
  word31744_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_31744 : refinedPackInterval 31744 1024 = cubicWord31744 :=
  interval31744_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
