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

/-! # Packed cubic spline interval beginning at 23552 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 23553. -/
private def word23552 : ℕ :=
  eval% refinedCubicLoopPiece 23552 128 183

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23552 : refinedPackInterval 23552 128 = word23552 := by
  rw [refined_cubic_interval_eq (piece := 183) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23681. -/
private def word23680 : ℕ :=
  eval% refinedCubicLoopPiece 23680 128 184

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23680 : refinedPackInterval 23680 128 = word23680 := by
  rw [refined_cubic_interval_eq (piece := 184) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23809. -/
private def word23808 : ℕ :=
  eval% refinedCubicLoopPiece 23808 128 185

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23808 : refinedPackInterval 23808 128 = word23808 := by
  rw [refined_cubic_interval_eq (piece := 185) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 23937. -/
private def word23936 : ℕ :=
  eval% refinedCubicLoopPiece 23936 128 186

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval23936 : refinedPackInterval 23936 128 = word23936 := by
  rw [refined_cubic_interval_eq (piece := 186) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24065. -/
private def word24064 : ℕ :=
  eval% refinedCubicLoopPiece 24064 128 187

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24064 : refinedPackInterval 24064 128 = word24064 := by
  rw [refined_cubic_interval_eq (piece := 187) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24193. -/
private def word24192 : ℕ :=
  eval% refinedCubicLoopPiece 24192 128 188

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24192 : refinedPackInterval 24192 128 = word24192 := by
  rw [refined_cubic_interval_eq (piece := 188) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24321. -/
private def word24320 : ℕ :=
  eval% refinedCubicLoopPiece 24320 128 189

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24320 : refinedPackInterval 24320 128 = word24320 := by
  rw [refined_cubic_interval_eq (piece := 189) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 24449. -/
private def word24448 : ℕ :=
  eval% refinedCubicLoopPiece 24448 128 190

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval24448 : refinedPackInterval 24448 128 = word24448 := by
  rw [refined_cubic_interval_eq (piece := 190) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word23552_256 : ℕ :=
  word23552 + (2 ^ 128) ^ 128 * word23680

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23552_256 : refinedPackInterval 23552 256 = word23552_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval23552,
    show 23552 + 128 = 23680 from rfl, interval23680, word23552_256]

/-- Pack consecutive certified intervals in one word. -/
private def word23808_256 : ℕ :=
  word23808 + (2 ^ 128) ^ 128 * word23936

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23808_256 : refinedPackInterval 23808 256 = word23808_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval23808,
    show 23808 + 128 = 23936 from rfl, interval23936, word23808_256]

/-- Pack consecutive certified intervals in one word. -/
private def word23552_512 : ℕ :=
  word23552_256 + (2 ^ 128) ^ 256 * word23808_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23552_512 : refinedPackInterval 23552 512 = word23552_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval23552_256,
    show 23552 + 256 = 23808 from rfl, interval23808_256, word23552_512]

/-- Pack consecutive certified intervals in one word. -/
private def word24064_256 : ℕ :=
  word24064 + (2 ^ 128) ^ 128 * word24192

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24064_256 : refinedPackInterval 24064 256 = word24064_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval24064,
    show 24064 + 128 = 24192 from rfl, interval24192, word24064_256]

/-- Pack consecutive certified intervals in one word. -/
private def word24320_256 : ℕ :=
  word24320 + (2 ^ 128) ^ 128 * word24448

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24320_256 : refinedPackInterval 24320 256 = word24320_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval24320,
    show 24320 + 128 = 24448 from rfl, interval24448, word24320_256]

/-- Pack consecutive certified intervals in one word. -/
private def word24064_512 : ℕ :=
  word24064_256 + (2 ^ 128) ^ 256 * word24320_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval24064_512 : refinedPackInterval 24064 512 = word24064_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval24064_256,
    show 24064 + 256 = 24320 from rfl, interval24320_256, word24064_512]

/-- Pack consecutive certified intervals in one word. -/
private def word23552_1024 : ℕ :=
  word23552_512 + (2 ^ 128) ^ 512 * word24064_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval23552_1024 : refinedPackInterval 23552 1024 = word23552_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval23552_512,
    show 23552 + 512 = 24064 from rfl, interval24064_512, word23552_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord23552 : ℕ :=
  word23552_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_23552 : refinedPackInterval 23552 1024 = cubicWord23552 :=
  interval23552_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
