/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock2500
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows2500Upper : ℚ :=
  (38402521047 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks2500Part0 ++ centerTicks2500Part1 ++ centerTicks2500Part2 ++ centerTicks2500Part3 ++
    centerTicks2500Part4 ++
    centerTicks2500Part5 ++
    centerTicks2500Part6 ++
    centerTicks2500Part7 ++
    centerTicks2500Part8 ++
    centerTicks2500Part9 ++
    centerTicks2500Part10 ++
    centerTicks2500Part11 ++
    centerTicks2500Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows2500Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows2500_upper_check :
    (centerRows2500.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows2500Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows2500_actual_upper :
    (centerRows2500.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows2500Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows2500 centerRows2500Upper centerRows2500_check
    centerRows2500_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
