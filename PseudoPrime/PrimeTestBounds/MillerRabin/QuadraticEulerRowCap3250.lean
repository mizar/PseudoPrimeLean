/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock3250
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows3250Upper : ℚ :=
  (29081405029 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks3250Part0 ++ centerTicks3250Part1 ++ centerTicks3250Part2 ++ centerTicks3250Part3 ++
    centerTicks3250Part4 ++
    centerTicks3250Part5 ++
    centerTicks3250Part6 ++
    centerTicks3250Part7 ++
    centerTicks3250Part8 ++
    centerTicks3250Part9 ++
    centerTicks3250Part10 ++
    centerTicks3250Part11 ++
    centerTicks3250Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows3250Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows3250_upper_check :
    (centerRows3250.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows3250Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows3250_actual_upper :
    (centerRows3250.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows3250Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows3250 centerRows3250Upper centerRows3250_check
    centerRows3250_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
