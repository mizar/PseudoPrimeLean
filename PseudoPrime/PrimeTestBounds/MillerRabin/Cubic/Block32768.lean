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

/-! # Packed cubic spline interval beginning at 32768 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 32769. -/
private def word32768 : ℕ :=
  eval% refinedCubicLoopPiece 32768 128 255

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32768 : refinedPackInterval 32768 128 = word32768 := by
  rw [refined_cubic_interval_eq (piece := 255) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 32897. -/
private def word32896 : ℕ :=
  eval% refinedCubicLoopPiece 32896 128 256

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval32896 : refinedPackInterval 32896 128 = word32896 := by
  rw [refined_cubic_interval_eq (piece := 256) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33025. -/
private def word33024 : ℕ :=
  eval% refinedCubicLoopPiece 33024 128 257

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33024 : refinedPackInterval 33024 128 = word33024 := by
  rw [refined_cubic_interval_eq (piece := 257) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33153. -/
private def word33152 : ℕ :=
  eval% refinedCubicLoopPiece 33152 128 258

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33152 : refinedPackInterval 33152 128 = word33152 := by
  rw [refined_cubic_interval_eq (piece := 258) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33281. -/
private def word33280 : ℕ :=
  eval% refinedCubicLoopPiece 33280 128 259

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33280 : refinedPackInterval 33280 128 = word33280 := by
  rw [refined_cubic_interval_eq (piece := 259) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33409. -/
private def word33408 : ℕ :=
  eval% refinedCubicLoopPiece 33408 128 260

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33408 : refinedPackInterval 33408 128 = word33408 := by
  rw [refined_cubic_interval_eq (piece := 260) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33537. -/
private def word33536 : ℕ :=
  eval% refinedCubicLoopPiece 33536 128 261

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33536 : refinedPackInterval 33536 128 = word33536 := by
  rw [refined_cubic_interval_eq (piece := 261) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 33665. -/
private def word33664 : ℕ :=
  eval% refinedCubicLoopPiece 33664 128 262

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval33664 : refinedPackInterval 33664 128 = word33664 := by
  rw [refined_cubic_interval_eq (piece := 262) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word32768_256 : ℕ :=
  word32768 + (2 ^ 128) ^ 128 * word32896

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32768_256 : refinedPackInterval 32768 256 = word32768_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval32768,
    show 32768 + 128 = 32896 from rfl, interval32896, word32768_256]

/-- Pack consecutive certified intervals in one word. -/
private def word33024_256 : ℕ :=
  word33024 + (2 ^ 128) ^ 128 * word33152

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33024_256 : refinedPackInterval 33024 256 = word33024_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval33024,
    show 33024 + 128 = 33152 from rfl, interval33152, word33024_256]

/-- Pack consecutive certified intervals in one word. -/
private def word32768_512 : ℕ :=
  word32768_256 + (2 ^ 128) ^ 256 * word33024_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32768_512 : refinedPackInterval 32768 512 = word32768_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval32768_256,
    show 32768 + 256 = 33024 from rfl, interval33024_256, word32768_512]

/-- Pack consecutive certified intervals in one word. -/
private def word33280_256 : ℕ :=
  word33280 + (2 ^ 128) ^ 128 * word33408

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33280_256 : refinedPackInterval 33280 256 = word33280_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval33280,
    show 33280 + 128 = 33408 from rfl, interval33408, word33280_256]

/-- Pack consecutive certified intervals in one word. -/
private def word33536_256 : ℕ :=
  word33536 + (2 ^ 128) ^ 128 * word33664

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33536_256 : refinedPackInterval 33536 256 = word33536_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval33536,
    show 33536 + 128 = 33664 from rfl, interval33664, word33536_256]

/-- Pack consecutive certified intervals in one word. -/
private def word33280_512 : ℕ :=
  word33280_256 + (2 ^ 128) ^ 256 * word33536_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval33280_512 : refinedPackInterval 33280 512 = word33280_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval33280_256,
    show 33280 + 256 = 33536 from rfl, interval33536_256, word33280_512]

/-- Pack consecutive certified intervals in one word. -/
private def word32768_1024 : ℕ :=
  word32768_512 + (2 ^ 128) ^ 512 * word33280_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval32768_1024 : refinedPackInterval 32768 1024 = word32768_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval32768_512,
    show 32768 + 512 = 33280 from rfl, interval33280_512, word32768_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord32768 : ℕ :=
  word32768_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_32768 : refinedPackInterval 32768 1024 = cubicWord32768 :=
  interval32768_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
