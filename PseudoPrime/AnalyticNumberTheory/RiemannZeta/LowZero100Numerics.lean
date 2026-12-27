/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
public import PseudoPrime.Analysis.RationalReciprocalSum
import Mathlib.Tactic

/-! # Rational lower brackets for the first 29 zero ordinates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The internally generated lower brackets give a paired reciprocal sum
below `11846/10000` for any ordinates above them. The exact rational check
does not assert that the brackets contain zeros. -/
theorem lowZero100_reciprocal_sharp (g : Fin 29 → ℝ) (hg : LowZero100LowerBounds g) :
    (∑ i, (2 : ℝ) / g i) < (11846 / 10000 : ℝ) := by
  have hp : ∀ i, 0 < lowZero100Lower i := by decide +kernel
  have hc : (∑ i, (2 : ℚ) / lowZero100Lower i) < 11846 / 10000 := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    Analysis.reciprocal_sum_lt_of_lower lowZero100Lower g hp hg hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
