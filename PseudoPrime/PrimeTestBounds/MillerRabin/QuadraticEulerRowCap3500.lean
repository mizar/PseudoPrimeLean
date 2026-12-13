/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock3500
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows3500Upper : ℚ :=
  (536635881 / 20000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks3500Part0 ++ centerTicks3500Part1 ++ centerTicks3500Part2 ++ centerTicks3500Part3 ++
    centerTicks3500Part4 ++
    centerTicks3500Part5 ++
    centerTicks3500Part6 ++
    centerTicks3500Part7 ++
    centerTicks3500Part8 ++
    centerTicks3500Part9 ++
    centerTicks3500Part10 ++
    centerTicks3500Part11 ++
    centerTicks3500Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows3500Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows3500_upper_check :
    (centerRows3500.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows3500Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows3500_actual_upper :
    (centerRows3500.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows3500Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows3500 centerRows3500Upper centerRows3500_check
    centerRows3500_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
