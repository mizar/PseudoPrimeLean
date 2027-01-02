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

/-! # Packed cubic spline interval beginning at 17408 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 17409. -/
private def word17408 : ℕ :=
  eval% refinedCubicLoopPiece 17408 128 135

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17408 : refinedPackInterval 17408 128 = word17408 := by
  rw [refined_cubic_interval_eq (piece := 135) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17537. -/
private def word17536 : ℕ :=
  eval% refinedCubicLoopPiece 17536 128 136

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17536 : refinedPackInterval 17536 128 = word17536 := by
  rw [refined_cubic_interval_eq (piece := 136) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17665. -/
private def word17664 : ℕ :=
  eval% refinedCubicLoopPiece 17664 128 137

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17664 : refinedPackInterval 17664 128 = word17664 := by
  rw [refined_cubic_interval_eq (piece := 137) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17793. -/
private def word17792 : ℕ :=
  eval% refinedCubicLoopPiece 17792 128 138

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17792 : refinedPackInterval 17792 128 = word17792 := by
  rw [refined_cubic_interval_eq (piece := 138) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 17921. -/
private def word17920 : ℕ :=
  eval% refinedCubicLoopPiece 17920 128 139

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval17920 : refinedPackInterval 17920 128 = word17920 := by
  rw [refined_cubic_interval_eq (piece := 139) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18049. -/
private def word18048 : ℕ :=
  eval% refinedCubicLoopPiece 18048 128 140

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18048 : refinedPackInterval 18048 128 = word18048 := by
  rw [refined_cubic_interval_eq (piece := 140) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18177. -/
private def word18176 : ℕ :=
  eval% refinedCubicLoopPiece 18176 128 141

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18176 : refinedPackInterval 18176 128 = word18176 := by
  rw [refined_cubic_interval_eq (piece := 141) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 18305. -/
private def word18304 : ℕ :=
  eval% refinedCubicLoopPiece 18304 128 142

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval18304 : refinedPackInterval 18304 128 = word18304 := by
  rw [refined_cubic_interval_eq (piece := 142) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word17408_256 : ℕ :=
  word17408 + (2 ^ 128) ^ 128 * word17536

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17408_256 : refinedPackInterval 17408 256 = word17408_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval17408,
    show 17408 + 128 = 17536 from rfl, interval17536, word17408_256]

/-- Pack consecutive certified intervals in one word. -/
private def word17664_256 : ℕ :=
  word17664 + (2 ^ 128) ^ 128 * word17792

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17664_256 : refinedPackInterval 17664 256 = word17664_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval17664,
    show 17664 + 128 = 17792 from rfl, interval17792, word17664_256]

/-- Pack consecutive certified intervals in one word. -/
private def word17408_512 : ℕ :=
  word17408_256 + (2 ^ 128) ^ 256 * word17664_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17408_512 : refinedPackInterval 17408 512 = word17408_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval17408_256,
    show 17408 + 256 = 17664 from rfl, interval17664_256, word17408_512]

/-- Pack consecutive certified intervals in one word. -/
private def word17920_256 : ℕ :=
  word17920 + (2 ^ 128) ^ 128 * word18048

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17920_256 : refinedPackInterval 17920 256 = word17920_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval17920,
    show 17920 + 128 = 18048 from rfl, interval18048, word17920_256]

/-- Pack consecutive certified intervals in one word. -/
private def word18176_256 : ℕ :=
  word18176 + (2 ^ 128) ^ 128 * word18304

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval18176_256 : refinedPackInterval 18176 256 = word18176_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval18176,
    show 18176 + 128 = 18304 from rfl, interval18304, word18176_256]

/-- Pack consecutive certified intervals in one word. -/
private def word17920_512 : ℕ :=
  word17920_256 + (2 ^ 128) ^ 256 * word18176_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17920_512 : refinedPackInterval 17920 512 = word17920_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval17920_256,
    show 17920 + 256 = 18176 from rfl, interval18176_256, word17920_512]

/-- Pack consecutive certified intervals in one word. -/
private def word17408_1024 : ℕ :=
  word17408_512 + (2 ^ 128) ^ 512 * word17920_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval17408_1024 : refinedPackInterval 17408 1024 = word17408_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval17408_512,
    show 17408 + 512 = 17920 from rfl, interval17920_512, word17408_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord17408 : ℕ :=
  word17408_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_17408 : refinedPackInterval 17408 1024 = cubicWord17408 :=
  interval17408_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
