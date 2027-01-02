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

/-! # Packed cubic spline interval beginning at 64512 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 64513. -/
private def word64512 : ℕ :=
  eval% refinedCubicLoopPiece 64512 128 503

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64512 : refinedPackInterval 64512 128 = word64512 := by
  rw [refined_cubic_interval_eq (piece := 503) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64641. -/
private def word64640 : ℕ :=
  eval% refinedCubicLoopPiece 64640 128 504

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64640 : refinedPackInterval 64640 128 = word64640 := by
  rw [refined_cubic_interval_eq (piece := 504) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64769. -/
private def word64768 : ℕ :=
  eval% refinedCubicLoopPiece 64768 128 505

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64768 : refinedPackInterval 64768 128 = word64768 := by
  rw [refined_cubic_interval_eq (piece := 505) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 64897. -/
private def word64896 : ℕ :=
  eval% refinedCubicLoopPiece 64896 128 506

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval64896 : refinedPackInterval 64896 128 = word64896 := by
  rw [refined_cubic_interval_eq (piece := 506) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65025. -/
private def word65024 : ℕ :=
  eval% refinedCubicLoopPiece 65024 128 507

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65024 : refinedPackInterval 65024 128 = word65024 := by
  rw [refined_cubic_interval_eq (piece := 507) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65153. -/
private def word65152 : ℕ :=
  eval% refinedCubicLoopPiece 65152 128 508

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65152 : refinedPackInterval 65152 128 = word65152 := by
  rw [refined_cubic_interval_eq (piece := 508) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65281. -/
private def word65280 : ℕ :=
  eval% refinedCubicLoopPiece 65280 128 509

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65280 : refinedPackInterval 65280 128 = word65280 := by
  rw [refined_cubic_interval_eq (piece := 509) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 65409. -/
private def word65408 : ℕ :=
  eval% refinedCubicLoopPiece 65408 128 510

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval65408 : refinedPackInterval 65408 128 = word65408 := by
  rw [refined_cubic_interval_eq (piece := 510) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word64512_256 : ℕ :=
  word64512 + (2 ^ 128) ^ 128 * word64640

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64512_256 : refinedPackInterval 64512 256 = word64512_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval64512,
    show 64512 + 128 = 64640 from rfl, interval64640, word64512_256]

/-- Pack consecutive certified intervals in one word. -/
private def word64768_256 : ℕ :=
  word64768 + (2 ^ 128) ^ 128 * word64896

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64768_256 : refinedPackInterval 64768 256 = word64768_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval64768,
    show 64768 + 128 = 64896 from rfl, interval64896, word64768_256]

/-- Pack consecutive certified intervals in one word. -/
private def word64512_512 : ℕ :=
  word64512_256 + (2 ^ 128) ^ 256 * word64768_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64512_512 : refinedPackInterval 64512 512 = word64512_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval64512_256,
    show 64512 + 256 = 64768 from rfl, interval64768_256, word64512_512]

/-- Pack consecutive certified intervals in one word. -/
private def word65024_256 : ℕ :=
  word65024 + (2 ^ 128) ^ 128 * word65152

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65024_256 : refinedPackInterval 65024 256 = word65024_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval65024,
    show 65024 + 128 = 65152 from rfl, interval65152, word65024_256]

/-- Pack consecutive certified intervals in one word. -/
private def word65280_256 : ℕ :=
  word65280 + (2 ^ 128) ^ 128 * word65408

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65280_256 : refinedPackInterval 65280 256 = word65280_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval65280,
    show 65280 + 128 = 65408 from rfl, interval65408, word65280_256]

/-- Pack consecutive certified intervals in one word. -/
private def word65024_512 : ℕ :=
  word65024_256 + (2 ^ 128) ^ 256 * word65280_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval65024_512 : refinedPackInterval 65024 512 = word65024_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval65024_256,
    show 65024 + 256 = 65280 from rfl, interval65280_256, word65024_512]

/-- Pack consecutive certified intervals in one word. -/
private def word64512_1024 : ℕ :=
  word64512_512 + (2 ^ 128) ^ 512 * word65024_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval64512_1024 : refinedPackInterval 64512 1024 = word64512_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval64512_512,
    show 64512 + 512 = 65024 from rfl, interval65024_512, word64512_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord64512 : ℕ :=
  word64512_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_64512 : refinedPackInterval 64512 1024 = cubicWord64512 :=
  interval64512_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
