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

/-! # Packed cubic spline interval beginning at 56320 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 56321. -/
private def word56320 : ℕ :=
  eval% refinedCubicLoopPiece 56320 128 439

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56320 : refinedPackInterval 56320 128 = word56320 := by
  rw [refined_cubic_interval_eq (piece := 439) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56449. -/
private def word56448 : ℕ :=
  eval% refinedCubicLoopPiece 56448 128 440

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56448 : refinedPackInterval 56448 128 = word56448 := by
  rw [refined_cubic_interval_eq (piece := 440) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56577. -/
private def word56576 : ℕ :=
  eval% refinedCubicLoopPiece 56576 128 441

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56576 : refinedPackInterval 56576 128 = word56576 := by
  rw [refined_cubic_interval_eq (piece := 441) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56705. -/
private def word56704 : ℕ :=
  eval% refinedCubicLoopPiece 56704 128 442

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56704 : refinedPackInterval 56704 128 = word56704 := by
  rw [refined_cubic_interval_eq (piece := 442) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56833. -/
private def word56832 : ℕ :=
  eval% refinedCubicLoopPiece 56832 128 443

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56832 : refinedPackInterval 56832 128 = word56832 := by
  rw [refined_cubic_interval_eq (piece := 443) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 56961. -/
private def word56960 : ℕ :=
  eval% refinedCubicLoopPiece 56960 128 444

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval56960 : refinedPackInterval 56960 128 = word56960 := by
  rw [refined_cubic_interval_eq (piece := 444) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57089. -/
private def word57088 : ℕ :=
  eval% refinedCubicLoopPiece 57088 128 445

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57088 : refinedPackInterval 57088 128 = word57088 := by
  rw [refined_cubic_interval_eq (piece := 445) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 57217. -/
private def word57216 : ℕ :=
  eval% refinedCubicLoopPiece 57216 128 446

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval57216 : refinedPackInterval 57216 128 = word57216 := by
  rw [refined_cubic_interval_eq (piece := 446) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word56320_256 : ℕ :=
  word56320 + (2 ^ 128) ^ 128 * word56448

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56320_256 : refinedPackInterval 56320 256 = word56320_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval56320,
    show 56320 + 128 = 56448 from rfl, interval56448, word56320_256]

/-- Pack consecutive certified intervals in one word. -/
private def word56576_256 : ℕ :=
  word56576 + (2 ^ 128) ^ 128 * word56704

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56576_256 : refinedPackInterval 56576 256 = word56576_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval56576,
    show 56576 + 128 = 56704 from rfl, interval56704, word56576_256]

/-- Pack consecutive certified intervals in one word. -/
private def word56320_512 : ℕ :=
  word56320_256 + (2 ^ 128) ^ 256 * word56576_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56320_512 : refinedPackInterval 56320 512 = word56320_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval56320_256,
    show 56320 + 256 = 56576 from rfl, interval56576_256, word56320_512]

/-- Pack consecutive certified intervals in one word. -/
private def word56832_256 : ℕ :=
  word56832 + (2 ^ 128) ^ 128 * word56960

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56832_256 : refinedPackInterval 56832 256 = word56832_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval56832,
    show 56832 + 128 = 56960 from rfl, interval56960, word56832_256]

/-- Pack consecutive certified intervals in one word. -/
private def word57088_256 : ℕ :=
  word57088 + (2 ^ 128) ^ 128 * word57216

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval57088_256 : refinedPackInterval 57088 256 = word57088_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval57088,
    show 57088 + 128 = 57216 from rfl, interval57216, word57088_256]

/-- Pack consecutive certified intervals in one word. -/
private def word56832_512 : ℕ :=
  word56832_256 + (2 ^ 128) ^ 256 * word57088_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56832_512 : refinedPackInterval 56832 512 = word56832_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval56832_256,
    show 56832 + 256 = 57088 from rfl, interval57088_256, word56832_512]

/-- Pack consecutive certified intervals in one word. -/
private def word56320_1024 : ℕ :=
  word56320_512 + (2 ^ 128) ^ 512 * word56832_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval56320_1024 : refinedPackInterval 56320 1024 = word56320_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval56320_512,
    show 56320 + 512 = 56832 from rfl, interval56832_512, word56320_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord56320 : ℕ :=
  word56320_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_56320 : refinedPackInterval 56320 1024 = cubicWord56320 :=
  interval56320_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
