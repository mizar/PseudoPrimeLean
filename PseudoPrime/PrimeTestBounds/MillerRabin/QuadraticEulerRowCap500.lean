/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock500
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows500Upper : ℚ :=
  (191134360639 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks500Part0 ++ centerTicks500Part1 ++ centerTicks500Part2 ++ centerTicks500Part3 ++
    centerTicks500Part4 ++
    centerTicks500Part5 ++
    centerTicks500Part6 ++
    centerTicks500Part7 ++
    centerTicks500Part8 ++
    centerTicks500Part9 ++
    centerTicks500Part10 ++
    centerTicks500Part11 ++
    centerTicks500Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows500Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows500_upper_check :
    (centerRows500.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows500Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows500_actual_upper :
    (centerRows500.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows500Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows500 centerRows500Upper centerRows500_check
    centerRows500_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
