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

/-! # Packed cubic spline interval beginning at 52224 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 52225. -/
private def word52224 : ℕ :=
  eval% refinedCubicLoopPiece 52224 128 407

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52224 : refinedPackInterval 52224 128 = word52224 := by
  rw [refined_cubic_interval_eq (piece := 407) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52353. -/
private def word52352 : ℕ :=
  eval% refinedCubicLoopPiece 52352 128 408

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52352 : refinedPackInterval 52352 128 = word52352 := by
  rw [refined_cubic_interval_eq (piece := 408) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52481. -/
private def word52480 : ℕ :=
  eval% refinedCubicLoopPiece 52480 128 409

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52480 : refinedPackInterval 52480 128 = word52480 := by
  rw [refined_cubic_interval_eq (piece := 409) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52609. -/
private def word52608 : ℕ :=
  eval% refinedCubicLoopPiece 52608 128 410

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52608 : refinedPackInterval 52608 128 = word52608 := by
  rw [refined_cubic_interval_eq (piece := 410) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52737. -/
private def word52736 : ℕ :=
  eval% refinedCubicLoopPiece 52736 128 411

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52736 : refinedPackInterval 52736 128 = word52736 := by
  rw [refined_cubic_interval_eq (piece := 411) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52865. -/
private def word52864 : ℕ :=
  eval% refinedCubicLoopPiece 52864 128 412

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52864 : refinedPackInterval 52864 128 = word52864 := by
  rw [refined_cubic_interval_eq (piece := 412) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 52993. -/
private def word52992 : ℕ :=
  eval% refinedCubicLoopPiece 52992 128 413

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval52992 : refinedPackInterval 52992 128 = word52992 := by
  rw [refined_cubic_interval_eq (piece := 413) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 53121. -/
private def word53120 : ℕ :=
  eval% refinedCubicLoopPiece 53120 128 414

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval53120 : refinedPackInterval 53120 128 = word53120 := by
  rw [refined_cubic_interval_eq (piece := 414) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word52224_256 : ℕ :=
  word52224 + (2 ^ 128) ^ 128 * word52352

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52224_256 : refinedPackInterval 52224 256 = word52224_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval52224,
    show 52224 + 128 = 52352 from rfl, interval52352, word52224_256]

/-- Pack consecutive certified intervals in one word. -/
private def word52480_256 : ℕ :=
  word52480 + (2 ^ 128) ^ 128 * word52608

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52480_256 : refinedPackInterval 52480 256 = word52480_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval52480,
    show 52480 + 128 = 52608 from rfl, interval52608, word52480_256]

/-- Pack consecutive certified intervals in one word. -/
private def word52224_512 : ℕ :=
  word52224_256 + (2 ^ 128) ^ 256 * word52480_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52224_512 : refinedPackInterval 52224 512 = word52224_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval52224_256,
    show 52224 + 256 = 52480 from rfl, interval52480_256, word52224_512]

/-- Pack consecutive certified intervals in one word. -/
private def word52736_256 : ℕ :=
  word52736 + (2 ^ 128) ^ 128 * word52864

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52736_256 : refinedPackInterval 52736 256 = word52736_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval52736,
    show 52736 + 128 = 52864 from rfl, interval52864, word52736_256]

/-- Pack consecutive certified intervals in one word. -/
private def word52992_256 : ℕ :=
  word52992 + (2 ^ 128) ^ 128 * word53120

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52992_256 : refinedPackInterval 52992 256 = word52992_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval52992,
    show 52992 + 128 = 53120 from rfl, interval53120, word52992_256]

/-- Pack consecutive certified intervals in one word. -/
private def word52736_512 : ℕ :=
  word52736_256 + (2 ^ 128) ^ 256 * word52992_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52736_512 : refinedPackInterval 52736 512 = word52736_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval52736_256,
    show 52736 + 256 = 52992 from rfl, interval52992_256, word52736_512]

/-- Pack consecutive certified intervals in one word. -/
private def word52224_1024 : ℕ :=
  word52224_512 + (2 ^ 128) ^ 512 * word52736_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval52224_1024 : refinedPackInterval 52224 1024 = word52224_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval52224_512,
    show 52224 + 512 = 52736 from rfl, interval52736_512, word52224_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord52224 : ℕ :=
  word52224_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_52224 : refinedPackInterval 52224 1024 = cubicWord52224 :=
  interval52224_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
