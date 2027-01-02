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

/-! # Packed cubic spline interval beginning at 47104 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 47105. -/
private def word47104 : ℕ :=
  eval% refinedCubicLoopPiece 47104 128 367

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47104 : refinedPackInterval 47104 128 = word47104 := by
  rw [refined_cubic_interval_eq (piece := 367) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47233. -/
private def word47232 : ℕ :=
  eval% refinedCubicLoopPiece 47232 128 368

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47232 : refinedPackInterval 47232 128 = word47232 := by
  rw [refined_cubic_interval_eq (piece := 368) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47361. -/
private def word47360 : ℕ :=
  eval% refinedCubicLoopPiece 47360 128 369

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47360 : refinedPackInterval 47360 128 = word47360 := by
  rw [refined_cubic_interval_eq (piece := 369) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47489. -/
private def word47488 : ℕ :=
  eval% refinedCubicLoopPiece 47488 128 370

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47488 : refinedPackInterval 47488 128 = word47488 := by
  rw [refined_cubic_interval_eq (piece := 370) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47617. -/
private def word47616 : ℕ :=
  eval% refinedCubicLoopPiece 47616 128 371

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47616 : refinedPackInterval 47616 128 = word47616 := by
  rw [refined_cubic_interval_eq (piece := 371) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47745. -/
private def word47744 : ℕ :=
  eval% refinedCubicLoopPiece 47744 128 372

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47744 : refinedPackInterval 47744 128 = word47744 := by
  rw [refined_cubic_interval_eq (piece := 372) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 47873. -/
private def word47872 : ℕ :=
  eval% refinedCubicLoopPiece 47872 128 373

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval47872 : refinedPackInterval 47872 128 = word47872 := by
  rw [refined_cubic_interval_eq (piece := 373) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 48001. -/
private def word48000 : ℕ :=
  eval% refinedCubicLoopPiece 48000 128 374

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval48000 : refinedPackInterval 48000 128 = word48000 := by
  rw [refined_cubic_interval_eq (piece := 374) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word47104_256 : ℕ :=
  word47104 + (2 ^ 128) ^ 128 * word47232

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47104_256 : refinedPackInterval 47104 256 = word47104_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval47104,
    show 47104 + 128 = 47232 from rfl, interval47232, word47104_256]

/-- Pack consecutive certified intervals in one word. -/
private def word47360_256 : ℕ :=
  word47360 + (2 ^ 128) ^ 128 * word47488

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47360_256 : refinedPackInterval 47360 256 = word47360_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval47360,
    show 47360 + 128 = 47488 from rfl, interval47488, word47360_256]

/-- Pack consecutive certified intervals in one word. -/
private def word47104_512 : ℕ :=
  word47104_256 + (2 ^ 128) ^ 256 * word47360_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47104_512 : refinedPackInterval 47104 512 = word47104_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval47104_256,
    show 47104 + 256 = 47360 from rfl, interval47360_256, word47104_512]

/-- Pack consecutive certified intervals in one word. -/
private def word47616_256 : ℕ :=
  word47616 + (2 ^ 128) ^ 128 * word47744

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47616_256 : refinedPackInterval 47616 256 = word47616_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval47616,
    show 47616 + 128 = 47744 from rfl, interval47744, word47616_256]

/-- Pack consecutive certified intervals in one word. -/
private def word47872_256 : ℕ :=
  word47872 + (2 ^ 128) ^ 128 * word48000

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47872_256 : refinedPackInterval 47872 256 = word47872_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval47872,
    show 47872 + 128 = 48000 from rfl, interval48000, word47872_256]

/-- Pack consecutive certified intervals in one word. -/
private def word47616_512 : ℕ :=
  word47616_256 + (2 ^ 128) ^ 256 * word47872_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47616_512 : refinedPackInterval 47616 512 = word47616_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval47616_256,
    show 47616 + 256 = 47872 from rfl, interval47872_256, word47616_512]

/-- Pack consecutive certified intervals in one word. -/
private def word47104_1024 : ℕ :=
  word47104_512 + (2 ^ 128) ^ 512 * word47616_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval47104_1024 : refinedPackInterval 47104 1024 = word47104_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval47104_512,
    show 47104 + 512 = 47616 from rfl, interval47616_512, word47104_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord47104 : ℕ :=
  word47104_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_47104 : refinedPackInterval 47104 1024 = cubicWord47104 :=
  interval47104_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
