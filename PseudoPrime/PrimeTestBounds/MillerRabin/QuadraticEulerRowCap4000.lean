/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock4000
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows4000Upper : ℚ :=
  (4670787703 / 200000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks4000Part0 ++ centerTicks4000Part1 ++ centerTicks4000Part2 ++ centerTicks4000Part3 ++
    centerTicks4000Part4 ++
    centerTicks4000Part5 ++
    centerTicks4000Part6 ++
    centerTicks4000Part7 ++
    centerTicks4000Part8 ++
    centerTicks4000Part9 ++
    centerTicks4000Part10 ++
    centerTicks4000Part11 ++
    centerTicks4000Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows4000Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows4000_upper_check :
    (centerRows4000.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows4000Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows4000_actual_upper :
    (centerRows4000.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows4000Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows4000 centerRows4000Upper centerRows4000_check
    centerRows4000_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
