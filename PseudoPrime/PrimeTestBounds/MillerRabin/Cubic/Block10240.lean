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

/-! # Packed cubic spline interval beginning at 10240 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 10241. -/
private def word10240 : ℕ :=
  eval% refinedCubicLoopPiece 10240 128 79

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10240 : refinedPackInterval 10240 128 = word10240 := by
  rw [refined_cubic_interval_eq (piece := 79) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10369. -/
private def word10368 : ℕ :=
  eval% refinedCubicLoopPiece 10368 128 80

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10368 : refinedPackInterval 10368 128 = word10368 := by
  rw [refined_cubic_interval_eq (piece := 80) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10497. -/
private def word10496 : ℕ :=
  eval% refinedCubicLoopPiece 10496 128 81

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10496 : refinedPackInterval 10496 128 = word10496 := by
  rw [refined_cubic_interval_eq (piece := 81) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10625. -/
private def word10624 : ℕ :=
  eval% refinedCubicLoopPiece 10624 128 82

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10624 : refinedPackInterval 10624 128 = word10624 := by
  rw [refined_cubic_interval_eq (piece := 82) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10753. -/
private def word10752 : ℕ :=
  eval% refinedCubicLoopPiece 10752 128 83

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10752 : refinedPackInterval 10752 128 = word10752 := by
  rw [refined_cubic_interval_eq (piece := 83) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 10881. -/
private def word10880 : ℕ :=
  eval% refinedCubicLoopPiece 10880 128 84

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval10880 : refinedPackInterval 10880 128 = word10880 := by
  rw [refined_cubic_interval_eq (piece := 84) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11009. -/
private def word11008 : ℕ :=
  eval% refinedCubicLoopPiece 11008 128 85

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11008 : refinedPackInterval 11008 128 = word11008 := by
  rw [refined_cubic_interval_eq (piece := 85) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 11137. -/
private def word11136 : ℕ :=
  eval% refinedCubicLoopPiece 11136 128 86

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval11136 : refinedPackInterval 11136 128 = word11136 := by
  rw [refined_cubic_interval_eq (piece := 86) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word10240_256 : ℕ :=
  word10240 + (2 ^ 128) ^ 128 * word10368

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10240_256 : refinedPackInterval 10240 256 = word10240_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval10240,
    show 10240 + 128 = 10368 from rfl, interval10368, word10240_256]

/-- Pack consecutive certified intervals in one word. -/
private def word10496_256 : ℕ :=
  word10496 + (2 ^ 128) ^ 128 * word10624

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10496_256 : refinedPackInterval 10496 256 = word10496_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval10496,
    show 10496 + 128 = 10624 from rfl, interval10624, word10496_256]

/-- Pack consecutive certified intervals in one word. -/
private def word10240_512 : ℕ :=
  word10240_256 + (2 ^ 128) ^ 256 * word10496_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10240_512 : refinedPackInterval 10240 512 = word10240_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval10240_256,
    show 10240 + 256 = 10496 from rfl, interval10496_256, word10240_512]

/-- Pack consecutive certified intervals in one word. -/
private def word10752_256 : ℕ :=
  word10752 + (2 ^ 128) ^ 128 * word10880

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10752_256 : refinedPackInterval 10752 256 = word10752_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval10752,
    show 10752 + 128 = 10880 from rfl, interval10880, word10752_256]

/-- Pack consecutive certified intervals in one word. -/
private def word11008_256 : ℕ :=
  word11008 + (2 ^ 128) ^ 128 * word11136

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval11008_256 : refinedPackInterval 11008 256 = word11008_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval11008,
    show 11008 + 128 = 11136 from rfl, interval11136, word11008_256]

/-- Pack consecutive certified intervals in one word. -/
private def word10752_512 : ℕ :=
  word10752_256 + (2 ^ 128) ^ 256 * word11008_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10752_512 : refinedPackInterval 10752 512 = word10752_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval10752_256,
    show 10752 + 256 = 11008 from rfl, interval11008_256, word10752_512]

/-- Pack consecutive certified intervals in one word. -/
private def word10240_1024 : ℕ :=
  word10240_512 + (2 ^ 128) ^ 512 * word10752_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval10240_1024 : refinedPackInterval 10240 1024 = word10240_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval10240_512,
    show 10240 + 512 = 10752 from rfl, interval10752_512, word10240_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord10240 : ℕ :=
  word10240_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_10240 : refinedPackInterval 10240 1024 = cubicWord10240 :=
  interval10240_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
