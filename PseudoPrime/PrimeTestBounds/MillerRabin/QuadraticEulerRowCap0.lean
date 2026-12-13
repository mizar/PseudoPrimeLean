/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock0
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows0Upper : ℚ :=
  (111401619303 / 25000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks0Part0 ++ centerTicks0Part1 ++ centerTicks0Part2 ++ centerTicks0Part3 ++
    centerTicks0Part4 ++
    centerTicks0Part5 ++
    centerTicks0Part6 ++
    centerTicks0Part7 ++
    centerTicks0Part8 ++
    centerTicks0Part9 ++
    centerTicks0Part10 ++
    centerTicks0Part11 ++
    centerTicks0Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows0Upper = true := by decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows0_upper_check :
    (centerRows0.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows0Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows0_actual_upper :
    (centerRows0.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows0Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows0 centerRows0Upper centerRows0_check
    centerRows0_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
