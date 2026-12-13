/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock3000
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows3000Upper : ℚ :=
  (31654155951 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks3000Part0 ++ centerTicks3000Part1 ++ centerTicks3000Part2 ++ centerTicks3000Part3 ++
    centerTicks3000Part4 ++
    centerTicks3000Part5 ++
    centerTicks3000Part6 ++
    centerTicks3000Part7 ++
    centerTicks3000Part8 ++
    centerTicks3000Part9 ++
    centerTicks3000Part10 ++
    centerTicks3000Part11 ++
    centerTicks3000Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows3000Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows3000_upper_check :
    (centerRows3000.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows3000Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows3000_actual_upper :
    (centerRows3000.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows3000Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows3000 centerRows3000Upper centerRows3000_check
    centerRows3000_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
