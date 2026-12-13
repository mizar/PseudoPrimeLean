/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock4500
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows4500Upper : ℚ :=
  (20710560241 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks4500Part0 ++ centerTicks4500Part1 ++ centerTicks4500Part2 ++ centerTicks4500Part3 ++
    centerTicks4500Part4 ++
    centerTicks4500Part5 ++
    centerTicks4500Part6 ++
    centerTicks4500Part7 ++
    centerTicks4500Part8 ++
    centerTicks4500Part9 ++
    centerTicks4500Part10 ++
    centerTicks4500Part11 ++
    centerTicks4500Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows4500Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows4500_upper_check :
    (centerRows4500.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows4500Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows4500_actual_upper :
    (centerRows4500.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows4500Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows4500 centerRows4500Upper centerRows4500_check
    centerRows4500_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
