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

/-! # Packed cubic spline interval beginning at 54272 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 54273. -/
private def word54272 : ℕ :=
  eval% refinedCubicLoopPiece 54272 128 423

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54272 : refinedPackInterval 54272 128 = word54272 := by
  rw [refined_cubic_interval_eq (piece := 423) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54401. -/
private def word54400 : ℕ :=
  eval% refinedCubicLoopPiece 54400 128 424

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54400 : refinedPackInterval 54400 128 = word54400 := by
  rw [refined_cubic_interval_eq (piece := 424) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54529. -/
private def word54528 : ℕ :=
  eval% refinedCubicLoopPiece 54528 128 425

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54528 : refinedPackInterval 54528 128 = word54528 := by
  rw [refined_cubic_interval_eq (piece := 425) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54657. -/
private def word54656 : ℕ :=
  eval% refinedCubicLoopPiece 54656 128 426

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54656 : refinedPackInterval 54656 128 = word54656 := by
  rw [refined_cubic_interval_eq (piece := 426) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54785. -/
private def word54784 : ℕ :=
  eval% refinedCubicLoopPiece 54784 128 427

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54784 : refinedPackInterval 54784 128 = word54784 := by
  rw [refined_cubic_interval_eq (piece := 427) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 54913. -/
private def word54912 : ℕ :=
  eval% refinedCubicLoopPiece 54912 128 428

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval54912 : refinedPackInterval 54912 128 = word54912 := by
  rw [refined_cubic_interval_eq (piece := 428) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55041. -/
private def word55040 : ℕ :=
  eval% refinedCubicLoopPiece 55040 128 429

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55040 : refinedPackInterval 55040 128 = word55040 := by
  rw [refined_cubic_interval_eq (piece := 429) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 55169. -/
private def word55168 : ℕ :=
  eval% refinedCubicLoopPiece 55168 128 430

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval55168 : refinedPackInterval 55168 128 = word55168 := by
  rw [refined_cubic_interval_eq (piece := 430) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word54272_256 : ℕ :=
  word54272 + (2 ^ 128) ^ 128 * word54400

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54272_256 : refinedPackInterval 54272 256 = word54272_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval54272,
    show 54272 + 128 = 54400 from rfl, interval54400, word54272_256]

/-- Pack consecutive certified intervals in one word. -/
private def word54528_256 : ℕ :=
  word54528 + (2 ^ 128) ^ 128 * word54656

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54528_256 : refinedPackInterval 54528 256 = word54528_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval54528,
    show 54528 + 128 = 54656 from rfl, interval54656, word54528_256]

/-- Pack consecutive certified intervals in one word. -/
private def word54272_512 : ℕ :=
  word54272_256 + (2 ^ 128) ^ 256 * word54528_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54272_512 : refinedPackInterval 54272 512 = word54272_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval54272_256,
    show 54272 + 256 = 54528 from rfl, interval54528_256, word54272_512]

/-- Pack consecutive certified intervals in one word. -/
private def word54784_256 : ℕ :=
  word54784 + (2 ^ 128) ^ 128 * word54912

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54784_256 : refinedPackInterval 54784 256 = word54784_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval54784,
    show 54784 + 128 = 54912 from rfl, interval54912, word54784_256]

/-- Pack consecutive certified intervals in one word. -/
private def word55040_256 : ℕ :=
  word55040 + (2 ^ 128) ^ 128 * word55168

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval55040_256 : refinedPackInterval 55040 256 = word55040_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval55040,
    show 55040 + 128 = 55168 from rfl, interval55168, word55040_256]

/-- Pack consecutive certified intervals in one word. -/
private def word54784_512 : ℕ :=
  word54784_256 + (2 ^ 128) ^ 256 * word55040_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54784_512 : refinedPackInterval 54784 512 = word54784_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval54784_256,
    show 54784 + 256 = 55040 from rfl, interval55040_256, word54784_512]

/-- Pack consecutive certified intervals in one word. -/
private def word54272_1024 : ℕ :=
  word54272_512 + (2 ^ 128) ^ 512 * word54784_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval54272_1024 : refinedPackInterval 54272 1024 = word54272_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval54272_512,
    show 54272 + 512 = 54784 from rfl, interval54784_512, word54272_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord54272 : ℕ :=
  word54272_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_54272 : refinedPackInterval 54272 1024 = cubicWord54272 :=
  interval54272_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
