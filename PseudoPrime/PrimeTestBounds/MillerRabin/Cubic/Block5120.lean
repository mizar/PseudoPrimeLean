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

/-! # Packed cubic spline interval beginning at 5120 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 5121. -/
private def word5120 : ℕ :=
  eval% refinedCubicLoopPiece 5120 128 39

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5120 : refinedPackInterval 5120 128 = word5120 := by
  rw [refined_cubic_interval_eq (piece := 39) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5249. -/
private def word5248 : ℕ :=
  eval% refinedCubicLoopPiece 5248 128 40

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5248 : refinedPackInterval 5248 128 = word5248 := by
  rw [refined_cubic_interval_eq (piece := 40) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5377. -/
private def word5376 : ℕ :=
  eval% refinedCubicLoopPiece 5376 128 41

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5376 : refinedPackInterval 5376 128 = word5376 := by
  rw [refined_cubic_interval_eq (piece := 41) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5505. -/
private def word5504 : ℕ :=
  eval% refinedCubicLoopPiece 5504 128 42

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5504 : refinedPackInterval 5504 128 = word5504 := by
  rw [refined_cubic_interval_eq (piece := 42) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5633. -/
private def word5632 : ℕ :=
  eval% refinedCubicLoopPiece 5632 128 43

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5632 : refinedPackInterval 5632 128 = word5632 := by
  rw [refined_cubic_interval_eq (piece := 43) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5761. -/
private def word5760 : ℕ :=
  eval% refinedCubicLoopPiece 5760 128 44

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5760 : refinedPackInterval 5760 128 = word5760 := by
  rw [refined_cubic_interval_eq (piece := 44) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 5889. -/
private def word5888 : ℕ :=
  eval% refinedCubicLoopPiece 5888 128 45

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval5888 : refinedPackInterval 5888 128 = word5888 := by
  rw [refined_cubic_interval_eq (piece := 45) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 6017. -/
private def word6016 : ℕ :=
  eval% refinedCubicLoopPiece 6016 128 46

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval6016 : refinedPackInterval 6016 128 = word6016 := by
  rw [refined_cubic_interval_eq (piece := 46) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word5120_256 : ℕ :=
  word5120 + (2 ^ 128) ^ 128 * word5248

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5120_256 : refinedPackInterval 5120 256 = word5120_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval5120,
    show 5120 + 128 = 5248 from rfl, interval5248, word5120_256]

/-- Pack consecutive certified intervals in one word. -/
private def word5376_256 : ℕ :=
  word5376 + (2 ^ 128) ^ 128 * word5504

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5376_256 : refinedPackInterval 5376 256 = word5376_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval5376,
    show 5376 + 128 = 5504 from rfl, interval5504, word5376_256]

/-- Pack consecutive certified intervals in one word. -/
private def word5120_512 : ℕ :=
  word5120_256 + (2 ^ 128) ^ 256 * word5376_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5120_512 : refinedPackInterval 5120 512 = word5120_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval5120_256,
    show 5120 + 256 = 5376 from rfl, interval5376_256, word5120_512]

/-- Pack consecutive certified intervals in one word. -/
private def word5632_256 : ℕ :=
  word5632 + (2 ^ 128) ^ 128 * word5760

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5632_256 : refinedPackInterval 5632 256 = word5632_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval5632,
    show 5632 + 128 = 5760 from rfl, interval5760, word5632_256]

/-- Pack consecutive certified intervals in one word. -/
private def word5888_256 : ℕ :=
  word5888 + (2 ^ 128) ^ 128 * word6016

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5888_256 : refinedPackInterval 5888 256 = word5888_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval5888,
    show 5888 + 128 = 6016 from rfl, interval6016, word5888_256]

/-- Pack consecutive certified intervals in one word. -/
private def word5632_512 : ℕ :=
  word5632_256 + (2 ^ 128) ^ 256 * word5888_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5632_512 : refinedPackInterval 5632 512 = word5632_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval5632_256,
    show 5632 + 256 = 5888 from rfl, interval5888_256, word5632_512]

/-- Pack consecutive certified intervals in one word. -/
private def word5120_1024 : ℕ :=
  word5120_512 + (2 ^ 128) ^ 512 * word5632_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval5120_1024 : refinedPackInterval 5120 1024 = word5120_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval5120_512,
    show 5120 + 512 = 5632 from rfl, interval5632_512, word5120_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord5120 : ℕ :=
  word5120_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_5120 : refinedPackInterval 5120 1024 = cubicWord5120 :=
  interval5120_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
