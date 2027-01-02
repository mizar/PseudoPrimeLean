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

/-! # Packed cubic spline interval beginning at 28672 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 28673. -/
private def word28672 : ℕ :=
  eval% refinedCubicLoopPiece 28672 128 223

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28672 : refinedPackInterval 28672 128 = word28672 := by
  rw [refined_cubic_interval_eq (piece := 223) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28801. -/
private def word28800 : ℕ :=
  eval% refinedCubicLoopPiece 28800 128 224

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28800 : refinedPackInterval 28800 128 = word28800 := by
  rw [refined_cubic_interval_eq (piece := 224) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 28929. -/
private def word28928 : ℕ :=
  eval% refinedCubicLoopPiece 28928 128 225

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval28928 : refinedPackInterval 28928 128 = word28928 := by
  rw [refined_cubic_interval_eq (piece := 225) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29057. -/
private def word29056 : ℕ :=
  eval% refinedCubicLoopPiece 29056 128 226

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29056 : refinedPackInterval 29056 128 = word29056 := by
  rw [refined_cubic_interval_eq (piece := 226) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29185. -/
private def word29184 : ℕ :=
  eval% refinedCubicLoopPiece 29184 128 227

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29184 : refinedPackInterval 29184 128 = word29184 := by
  rw [refined_cubic_interval_eq (piece := 227) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29313. -/
private def word29312 : ℕ :=
  eval% refinedCubicLoopPiece 29312 128 228

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29312 : refinedPackInterval 29312 128 = word29312 := by
  rw [refined_cubic_interval_eq (piece := 228) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29441. -/
private def word29440 : ℕ :=
  eval% refinedCubicLoopPiece 29440 128 229

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29440 : refinedPackInterval 29440 128 = word29440 := by
  rw [refined_cubic_interval_eq (piece := 229) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 29569. -/
private def word29568 : ℕ :=
  eval% refinedCubicLoopPiece 29568 128 230

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval29568 : refinedPackInterval 29568 128 = word29568 := by
  rw [refined_cubic_interval_eq (piece := 230) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word28672_256 : ℕ :=
  word28672 + (2 ^ 128) ^ 128 * word28800

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28672_256 : refinedPackInterval 28672 256 = word28672_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval28672,
    show 28672 + 128 = 28800 from rfl, interval28800, word28672_256]

/-- Pack consecutive certified intervals in one word. -/
private def word28928_256 : ℕ :=
  word28928 + (2 ^ 128) ^ 128 * word29056

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28928_256 : refinedPackInterval 28928 256 = word28928_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval28928,
    show 28928 + 128 = 29056 from rfl, interval29056, word28928_256]

/-- Pack consecutive certified intervals in one word. -/
private def word28672_512 : ℕ :=
  word28672_256 + (2 ^ 128) ^ 256 * word28928_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28672_512 : refinedPackInterval 28672 512 = word28672_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval28672_256,
    show 28672 + 256 = 28928 from rfl, interval28928_256, word28672_512]

/-- Pack consecutive certified intervals in one word. -/
private def word29184_256 : ℕ :=
  word29184 + (2 ^ 128) ^ 128 * word29312

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29184_256 : refinedPackInterval 29184 256 = word29184_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval29184,
    show 29184 + 128 = 29312 from rfl, interval29312, word29184_256]

/-- Pack consecutive certified intervals in one word. -/
private def word29440_256 : ℕ :=
  word29440 + (2 ^ 128) ^ 128 * word29568

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29440_256 : refinedPackInterval 29440 256 = word29440_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval29440,
    show 29440 + 128 = 29568 from rfl, interval29568, word29440_256]

/-- Pack consecutive certified intervals in one word. -/
private def word29184_512 : ℕ :=
  word29184_256 + (2 ^ 128) ^ 256 * word29440_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval29184_512 : refinedPackInterval 29184 512 = word29184_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval29184_256,
    show 29184 + 256 = 29440 from rfl, interval29440_256, word29184_512]

/-- Pack consecutive certified intervals in one word. -/
private def word28672_1024 : ℕ :=
  word28672_512 + (2 ^ 128) ^ 512 * word29184_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval28672_1024 : refinedPackInterval 28672 1024 = word28672_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval28672_512,
    show 28672 + 512 = 29184 from rfl, interval29184_512, word28672_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord28672 : ℕ :=
  word28672_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_28672 : refinedPackInterval 28672 1024 = cubicWord28672 :=
  interval28672_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
