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

/-! # Packed cubic spline interval beginning at 14336 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 14337. -/
private def word14336 : ℕ :=
  eval% refinedCubicLoopPiece 14336 128 111

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14336 : refinedPackInterval 14336 128 = word14336 := by
  rw [refined_cubic_interval_eq (piece := 111) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14465. -/
private def word14464 : ℕ :=
  eval% refinedCubicLoopPiece 14464 128 112

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14464 : refinedPackInterval 14464 128 = word14464 := by
  rw [refined_cubic_interval_eq (piece := 112) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14593. -/
private def word14592 : ℕ :=
  eval% refinedCubicLoopPiece 14592 128 113

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14592 : refinedPackInterval 14592 128 = word14592 := by
  rw [refined_cubic_interval_eq (piece := 113) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14721. -/
private def word14720 : ℕ :=
  eval% refinedCubicLoopPiece 14720 128 114

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14720 : refinedPackInterval 14720 128 = word14720 := by
  rw [refined_cubic_interval_eq (piece := 114) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14849. -/
private def word14848 : ℕ :=
  eval% refinedCubicLoopPiece 14848 128 115

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14848 : refinedPackInterval 14848 128 = word14848 := by
  rw [refined_cubic_interval_eq (piece := 115) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 14977. -/
private def word14976 : ℕ :=
  eval% refinedCubicLoopPiece 14976 128 116

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval14976 : refinedPackInterval 14976 128 = word14976 := by
  rw [refined_cubic_interval_eq (piece := 116) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15105. -/
private def word15104 : ℕ :=
  eval% refinedCubicLoopPiece 15104 128 117

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15104 : refinedPackInterval 15104 128 = word15104 := by
  rw [refined_cubic_interval_eq (piece := 117) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 15233. -/
private def word15232 : ℕ :=
  eval% refinedCubicLoopPiece 15232 128 118

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval15232 : refinedPackInterval 15232 128 = word15232 := by
  rw [refined_cubic_interval_eq (piece := 118) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word14336_256 : ℕ :=
  word14336 + (2 ^ 128) ^ 128 * word14464

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14336_256 : refinedPackInterval 14336 256 = word14336_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval14336,
    show 14336 + 128 = 14464 from rfl, interval14464, word14336_256]

/-- Pack consecutive certified intervals in one word. -/
private def word14592_256 : ℕ :=
  word14592 + (2 ^ 128) ^ 128 * word14720

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14592_256 : refinedPackInterval 14592 256 = word14592_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval14592,
    show 14592 + 128 = 14720 from rfl, interval14720, word14592_256]

/-- Pack consecutive certified intervals in one word. -/
private def word14336_512 : ℕ :=
  word14336_256 + (2 ^ 128) ^ 256 * word14592_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14336_512 : refinedPackInterval 14336 512 = word14336_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval14336_256,
    show 14336 + 256 = 14592 from rfl, interval14592_256, word14336_512]

/-- Pack consecutive certified intervals in one word. -/
private def word14848_256 : ℕ :=
  word14848 + (2 ^ 128) ^ 128 * word14976

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14848_256 : refinedPackInterval 14848 256 = word14848_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval14848,
    show 14848 + 128 = 14976 from rfl, interval14976, word14848_256]

/-- Pack consecutive certified intervals in one word. -/
private def word15104_256 : ℕ :=
  word15104 + (2 ^ 128) ^ 128 * word15232

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval15104_256 : refinedPackInterval 15104 256 = word15104_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval15104,
    show 15104 + 128 = 15232 from rfl, interval15232, word15104_256]

/-- Pack consecutive certified intervals in one word. -/
private def word14848_512 : ℕ :=
  word14848_256 + (2 ^ 128) ^ 256 * word15104_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14848_512 : refinedPackInterval 14848 512 = word14848_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval14848_256,
    show 14848 + 256 = 15104 from rfl, interval15104_256, word14848_512]

/-- Pack consecutive certified intervals in one word. -/
private def word14336_1024 : ℕ :=
  word14336_512 + (2 ^ 128) ^ 512 * word14848_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval14336_1024 : refinedPackInterval 14336 1024 = word14336_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval14336_512,
    show 14336 + 512 = 14848 from rfl, interval14848_512, word14336_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord14336 : ℕ :=
  word14336_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_14336 : refinedPackInterval 14336 1024 = cubicWord14336 :=
  interval14336_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
