/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock2250
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows2250Upper : ℚ :=
  (42717313539 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks2250Part0 ++ centerTicks2250Part1 ++ centerTicks2250Part2 ++ centerTicks2250Part3 ++
    centerTicks2250Part4 ++
    centerTicks2250Part5 ++
    centerTicks2250Part6 ++
    centerTicks2250Part7 ++
    centerTicks2250Part8 ++
    centerTicks2250Part9 ++
    centerTicks2250Part10 ++
    centerTicks2250Part11 ++
    centerTicks2250Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows2250Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows2250_upper_check :
    (centerRows2250.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows2250Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows2250_actual_upper :
    (centerRows2250.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows2250Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows2250 centerRows2250Upper centerRows2250_check
    centerRows2250_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
