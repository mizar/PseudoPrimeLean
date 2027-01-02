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

/-! # Packed cubic spline interval beginning at 44032 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 44033. -/
private def word44032 : ℕ :=
  eval% refinedCubicLoopPiece 44032 128 343

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44032 : refinedPackInterval 44032 128 = word44032 := by
  rw [refined_cubic_interval_eq (piece := 343) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44161. -/
private def word44160 : ℕ :=
  eval% refinedCubicLoopPiece 44160 128 344

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44160 : refinedPackInterval 44160 128 = word44160 := by
  rw [refined_cubic_interval_eq (piece := 344) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44289. -/
private def word44288 : ℕ :=
  eval% refinedCubicLoopPiece 44288 128 345

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44288 : refinedPackInterval 44288 128 = word44288 := by
  rw [refined_cubic_interval_eq (piece := 345) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44417. -/
private def word44416 : ℕ :=
  eval% refinedCubicLoopPiece 44416 128 346

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44416 : refinedPackInterval 44416 128 = word44416 := by
  rw [refined_cubic_interval_eq (piece := 346) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44545. -/
private def word44544 : ℕ :=
  eval% refinedCubicLoopPiece 44544 128 347

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44544 : refinedPackInterval 44544 128 = word44544 := by
  rw [refined_cubic_interval_eq (piece := 347) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44673. -/
private def word44672 : ℕ :=
  eval% refinedCubicLoopPiece 44672 128 348

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44672 : refinedPackInterval 44672 128 = word44672 := by
  rw [refined_cubic_interval_eq (piece := 348) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44801. -/
private def word44800 : ℕ :=
  eval% refinedCubicLoopPiece 44800 128 349

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44800 : refinedPackInterval 44800 128 = word44800 := by
  rw [refined_cubic_interval_eq (piece := 349) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 44929. -/
private def word44928 : ℕ :=
  eval% refinedCubicLoopPiece 44928 128 350

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval44928 : refinedPackInterval 44928 128 = word44928 := by
  rw [refined_cubic_interval_eq (piece := 350) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word44032_256 : ℕ :=
  word44032 + (2 ^ 128) ^ 128 * word44160

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44032_256 : refinedPackInterval 44032 256 = word44032_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval44032,
    show 44032 + 128 = 44160 from rfl, interval44160, word44032_256]

/-- Pack consecutive certified intervals in one word. -/
private def word44288_256 : ℕ :=
  word44288 + (2 ^ 128) ^ 128 * word44416

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44288_256 : refinedPackInterval 44288 256 = word44288_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval44288,
    show 44288 + 128 = 44416 from rfl, interval44416, word44288_256]

/-- Pack consecutive certified intervals in one word. -/
private def word44032_512 : ℕ :=
  word44032_256 + (2 ^ 128) ^ 256 * word44288_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44032_512 : refinedPackInterval 44032 512 = word44032_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval44032_256,
    show 44032 + 256 = 44288 from rfl, interval44288_256, word44032_512]

/-- Pack consecutive certified intervals in one word. -/
private def word44544_256 : ℕ :=
  word44544 + (2 ^ 128) ^ 128 * word44672

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44544_256 : refinedPackInterval 44544 256 = word44544_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval44544,
    show 44544 + 128 = 44672 from rfl, interval44672, word44544_256]

/-- Pack consecutive certified intervals in one word. -/
private def word44800_256 : ℕ :=
  word44800 + (2 ^ 128) ^ 128 * word44928

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44800_256 : refinedPackInterval 44800 256 = word44800_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval44800,
    show 44800 + 128 = 44928 from rfl, interval44928, word44800_256]

/-- Pack consecutive certified intervals in one word. -/
private def word44544_512 : ℕ :=
  word44544_256 + (2 ^ 128) ^ 256 * word44800_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44544_512 : refinedPackInterval 44544 512 = word44544_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval44544_256,
    show 44544 + 256 = 44800 from rfl, interval44800_256, word44544_512]

/-- Pack consecutive certified intervals in one word. -/
private def word44032_1024 : ℕ :=
  word44032_512 + (2 ^ 128) ^ 512 * word44544_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval44032_1024 : refinedPackInterval 44032 1024 = word44032_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval44032_512,
    show 44032 + 512 = 44544 from rfl, interval44544_512, word44032_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord44032 : ℕ :=
  word44032_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_44032 : refinedPackInterval 44032 1024 = cubicWord44032 :=
  interval44032_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
