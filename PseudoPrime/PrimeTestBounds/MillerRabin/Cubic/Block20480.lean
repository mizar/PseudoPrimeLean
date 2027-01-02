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

/-! # Packed cubic spline interval beginning at 20480 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.Cubic

/-- Candidate digits for the cubic interval starting at sample index 20481. -/
private def word20480 : ℕ :=
  eval% refinedCubicLoopPiece 20480 128 159

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20480 : refinedPackInterval 20480 128 = word20480 := by
  rw [refined_cubic_interval_eq (piece := 159) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20609. -/
private def word20608 : ℕ :=
  eval% refinedCubicLoopPiece 20608 128 160

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20608 : refinedPackInterval 20608 128 = word20608 := by
  rw [refined_cubic_interval_eq (piece := 160) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20737. -/
private def word20736 : ℕ :=
  eval% refinedCubicLoopPiece 20736 128 161

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20736 : refinedPackInterval 20736 128 = word20736 := by
  rw [refined_cubic_interval_eq (piece := 161) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20865. -/
private def word20864 : ℕ :=
  eval% refinedCubicLoopPiece 20864 128 162

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20864 : refinedPackInterval 20864 128 = word20864 := by
  rw [refined_cubic_interval_eq (piece := 162) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 20993. -/
private def word20992 : ℕ :=
  eval% refinedCubicLoopPiece 20992 128 163

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval20992 : refinedPackInterval 20992 128 = word20992 := by
  rw [refined_cubic_interval_eq (piece := 163) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21121. -/
private def word21120 : ℕ :=
  eval% refinedCubicLoopPiece 21120 128 164

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21120 : refinedPackInterval 21120 128 = word21120 := by
  rw [refined_cubic_interval_eq (piece := 164) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21249. -/
private def word21248 : ℕ :=
  eval% refinedCubicLoopPiece 21248 128 165

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21248 : refinedPackInterval 21248 128 = word21248 := by
  rw [refined_cubic_interval_eq (piece := 165) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Candidate digits for the cubic interval starting at sample index 21377. -/
private def word21376 : ℕ :=
  eval% refinedCubicLoopPiece 21376 128 166

-- Reduction compares two packed computations of the same 128 sample digits.
set_option maxRecDepth 4096 in
/-- Verify the candidate digits against the cubic piece containing both endpoints. -/
private theorem interval21376 : refinedPackInterval 21376 128 = word21376 := by
  rw [refined_cubic_interval_eq (piece := 166) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Pack consecutive certified intervals in one word. -/
private def word20480_256 : ℕ :=
  word20480 + (2 ^ 128) ^ 128 * word20608

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20480_256 : refinedPackInterval 20480 256 = word20480_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval20480,
    show 20480 + 128 = 20608 from rfl, interval20608, word20480_256]

/-- Pack consecutive certified intervals in one word. -/
private def word20736_256 : ℕ :=
  word20736 + (2 ^ 128) ^ 128 * word20864

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20736_256 : refinedPackInterval 20736 256 = word20736_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval20736,
    show 20736 + 128 = 20864 from rfl, interval20864, word20736_256]

/-- Pack consecutive certified intervals in one word. -/
private def word20480_512 : ℕ :=
  word20480_256 + (2 ^ 128) ^ 256 * word20736_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20480_512 : refinedPackInterval 20480 512 = word20480_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval20480_256,
    show 20480 + 256 = 20736 from rfl, interval20736_256, word20480_512]

/-- Pack consecutive certified intervals in one word. -/
private def word20992_256 : ℕ :=
  word20992 + (2 ^ 128) ^ 128 * word21120

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20992_256 : refinedPackInterval 20992 256 = word20992_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval20992,
    show 20992 + 128 = 21120 from rfl, interval21120, word20992_256]

/-- Pack consecutive certified intervals in one word. -/
private def word21248_256 : ℕ :=
  word21248 + (2 ^ 128) ^ 128 * word21376

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval21248_256 : refinedPackInterval 21248 256 = word21248_256 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, refined_pack_interval_add, interval21248,
    show 21248 + 128 = 21376 from rfl, interval21376, word21248_256]

/-- Pack consecutive certified intervals in one word. -/
private def word20992_512 : ℕ :=
  word20992_256 + (2 ^ 128) ^ 256 * word21248_256

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20992_512 : refinedPackInterval 20992 512 = word20992_512 := by
  rw [show (512 : ℕ) = 256 + 256 from rfl, refined_pack_interval_add, interval20992_256,
    show 20992 + 256 = 21248 from rfl, interval21248_256, word20992_512]

/-- Pack consecutive certified intervals in one word. -/
private def word20480_1024 : ℕ :=
  word20480_512 + (2 ^ 128) ^ 512 * word20992_512

/-- Join the exact digits of two adjacent cubic intervals. -/
private theorem interval20480_1024 : refinedPackInterval 20480 1024 = word20480_1024 := by
  rw [show (1024 : ℕ) = 512 + 512 from rfl, refined_pack_interval_add, interval20480_512,
    show 20480 + 512 = 20992 from rfl, interval20992_512, word20480_1024]

/-- The packed cubic word exported for interval assembly. -/
public def cubicWord20480 : ℕ :=
  word20480_1024

/-- The packed word represents the exact verified cubic interval. -/
public theorem cubic_interval_20480 : refinedPackInterval 20480 1024 = cubicWord20480 :=
  interval20480_1024

end PseudoPrime.PrimeTestBounds.MillerRabin.Cubic
