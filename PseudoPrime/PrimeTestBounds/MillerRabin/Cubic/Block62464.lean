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

/-! # Packed cubic spline interval beginning at 62464 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 62465. -/
private def word62464 : ℕ :=
  eval% refinedCubicLoopPiece 62464 128 487

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62464 : refinedPackInterval 62464 128 = word62464 := by
  rw [refined_cubic_interval_eq (piece := 487) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62593. -/
private def word62592 : ℕ :=
  eval% refinedCubicLoopPiece 62592 128 488

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62592 : refinedPackInterval 62592 128 = word62592 := by
  rw [refined_cubic_interval_eq (piece := 488) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62721. -/
private def word62720 : ℕ :=
  eval% refinedCubicLoopPiece 62720 128 489

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62720 : refinedPackInterval 62720 128 = word62720 := by
  rw [refined_cubic_interval_eq (piece := 489) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62849. -/
private def word62848 : ℕ :=
  eval% refinedCubicLoopPiece 62848 128 490

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62848 : refinedPackInterval 62848 128 = word62848 := by
  rw [refined_cubic_interval_eq (piece := 490) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 62977. -/
private def word62976 : ℕ :=
  eval% refinedCubicLoopPiece 62976 128 491

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval62976 : refinedPackInterval 62976 128 = word62976 := by
  rw [refined_cubic_interval_eq (piece := 491) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63105. -/
private def word63104 : ℕ :=
  eval% refinedCubicLoopPiece 63104 128 492

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63104 : refinedPackInterval 63104 128 = word63104 := by
  rw [refined_cubic_interval_eq (piece := 492) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63233. -/
private def word63232 : ℕ :=
  eval% refinedCubicLoopPiece 63232 128 493

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63232 : refinedPackInterval 63232 128 = word63232 := by
  rw [refined_cubic_interval_eq (piece := 493) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 63361. -/
private def word63360 : ℕ :=
  eval% refinedCubicLoopPiece 63360 128 494

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval63360 : refinedPackInterval 63360 128 = word63360 := by
  rw [refined_cubic_interval_eq (piece := 494) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word62464_256 : ℕ :=
  word62464 + (2 ^ 128) ^ 128 * word62592

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62464_256 : refinedPackInterval 62464 256 = word62464_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval62464,
    show 62464 + 128 = 62592 from rfl, interval62592, word62464_256]

/-- Pack consecutive certified intervals in one word. -/
private def word62720_256 : ℕ :=
  word62720 + (2 ^ 128) ^ 128 * word62848

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62720_256 : refinedPackInterval 62720 256 = word62720_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval62720,
    show 62720 + 128 = 62848 from rfl, interval62848, word62720_256]

/-- Pack consecutive certified intervals in one word. -/
private def word62464_512 : ℕ :=
  word62464_256 + (2 ^ 128) ^ 256 * word62720_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62464_512 : refinedPackInterval 62464 512 = word62464_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval62464_256,
    show 62464 + 256 = 62720 from rfl, interval62720_256, word62464_512]

/-- Pack consecutive certified intervals in one word. -/
private def word62976_256 : ℕ :=
  word62976 + (2 ^ 128) ^ 128 * word63104

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62976_256 : refinedPackInterval 62976 256 = word62976_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval62976,
    show 62976 + 128 = 63104 from rfl, interval63104, word62976_256]

/-- Pack consecutive certified intervals in one word. -/
private def word63232_256 : ℕ :=
  word63232 + (2 ^ 128) ^ 128 * word63360

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval63232_256 : refinedPackInterval 63232 256 = word63232_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval63232,
    show 63232 + 128 = 63360 from rfl, interval63360, word63232_256]

/-- Pack consecutive certified intervals in one word. -/
private def word62976_512 : ℕ :=
  word62976_256 + (2 ^ 128) ^ 256 * word63232_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62976_512 : refinedPackInterval 62976 512 = word62976_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval62976_256,
    show 62976 + 256 = 63232 from rfl, interval63232_256, word62976_512]

/-- Pack consecutive certified intervals in one word. -/
private def word62464_1024 : ℕ :=
  word62464_512 + (2 ^ 128) ^ 512 * word62976_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval62464_1024 : refinedPackInterval 62464 1024 = word62464_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval62464_512,
    show 62464 + 512 = 62976 from rfl, interval62976_512, word62464_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord62464 : ℕ :=
  word62464_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_62464 : refinedPackInterval 62464 1024 = cubicWord62464 :=
  interval62464_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
