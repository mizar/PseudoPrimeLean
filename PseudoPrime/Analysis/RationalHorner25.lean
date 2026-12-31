/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RationalHorner16Correct

/-! # Horner evaluation of the certified 25-term phase polynomial -/

public section

namespace PseudoPrime.Analysis

/-- For every rational phase v, the depth-24 recurrence equals the 25-term
Taylor sum. Specialize the common identity for the interval phase checks. -/
theorem rational_horner25_poly (v : ℚ) :
    rationalExpHorner (0, v) 24 0 = rationalPhaseTaylor v 25 := by
  exact rational_horner_phase_poly v 24

end PseudoPrime.Analysis
