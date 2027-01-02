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

/-! # Packed cubic spline interval beginning at 24576 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 24577. -/
private def word24576 : ℕ :=
  eval% refinedCubicLoopPiece 24576 128 191

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24576 : refinedPackInterval 24576 128 = word24576 := by
  rw [refined_cubic_interval_eq (piece := 191) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24705. -/
private def word24704 : ℕ :=
  eval% refinedCubicLoopPiece 24704 128 192

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24704 : refinedPackInterval 24704 128 = word24704 := by
  rw [refined_cubic_interval_eq (piece := 192) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24833. -/
private def word24832 : ℕ :=
  eval% refinedCubicLoopPiece 24832 128 193

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24832 : refinedPackInterval 24832 128 = word24832 := by
  rw [refined_cubic_interval_eq (piece := 193) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24961. -/
private def word24960 : ℕ :=
  eval% refinedCubicLoopPiece 24960 128 194

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24960 : refinedPackInterval 24960 128 = word24960 := by
  rw [refined_cubic_interval_eq (piece := 194) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25089. -/
private def word25088 : ℕ :=
  eval% refinedCubicLoopPiece 25088 128 195

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25088 : refinedPackInterval 25088 128 = word25088 := by
  rw [refined_cubic_interval_eq (piece := 195) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25217. -/
private def word25216 : ℕ :=
  eval% refinedCubicLoopPiece 25216 128 196

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25216 : refinedPackInterval 25216 128 = word25216 := by
  rw [refined_cubic_interval_eq (piece := 196) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25345. -/
private def word25344 : ℕ :=
  eval% refinedCubicLoopPiece 25344 128 197

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25344 : refinedPackInterval 25344 128 = word25344 := by
  rw [refined_cubic_interval_eq (piece := 197) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 25473. -/
private def word25472 : ℕ :=
  eval% refinedCubicLoopPiece 25472 128 198

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval25472 : refinedPackInterval 25472 128 = word25472 := by
  rw [refined_cubic_interval_eq (piece := 198) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word24576_256 : ℕ :=
  word24576 + (2 ^ 128) ^ 128 * word24704

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24576_256 : refinedPackInterval 24576 256 = word24576_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval24576,
    show 24576 + 128 = 24704 from rfl, interval24704, word24576_256]

/-- Pack consecutive certified intervals in one word. -/
private def word24832_256 : ℕ :=
  word24832 + (2 ^ 128) ^ 128 * word24960

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24832_256 : refinedPackInterval 24832 256 = word24832_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval24832,
    show 24832 + 128 = 24960 from rfl, interval24960, word24832_256]

/-- Pack consecutive certified intervals in one word. -/
private def word24576_512 : ℕ :=
  word24576_256 + (2 ^ 128) ^ 256 * word24832_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24576_512 : refinedPackInterval 24576 512 = word24576_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval24576_256,
    show 24576 + 256 = 24832 from rfl, interval24832_256, word24576_512]

/-- Pack consecutive certified intervals in one word. -/
private def word25088_256 : ℕ :=
  word25088 + (2 ^ 128) ^ 128 * word25216

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25088_256 : refinedPackInterval 25088 256 = word25088_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval25088,
    show 25088 + 128 = 25216 from rfl, interval25216, word25088_256]

/-- Pack consecutive certified intervals in one word. -/
private def word25344_256 : ℕ :=
  word25344 + (2 ^ 128) ^ 128 * word25472

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25344_256 : refinedPackInterval 25344 256 = word25344_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval25344,
    show 25344 + 128 = 25472 from rfl, interval25472, word25344_256]

/-- Pack consecutive certified intervals in one word. -/
private def word25088_512 : ℕ :=
  word25088_256 + (2 ^ 128) ^ 256 * word25344_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval25088_512 : refinedPackInterval 25088 512 = word25088_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval25088_256,
    show 25088 + 256 = 25344 from rfl, interval25344_256, word25088_512]

/-- Pack consecutive certified intervals in one word. -/
private def word24576_1024 : ℕ :=
  word24576_512 + (2 ^ 128) ^ 512 * word25088_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24576_1024 : refinedPackInterval 24576 1024 = word24576_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval24576_512,
    show 24576 + 512 = 25088 from rfl, interval25088_512, word24576_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord24576 : ℕ :=
  word24576_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_24576 : refinedPackInterval 24576 1024 = cubicWord24576 :=
  interval24576_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
