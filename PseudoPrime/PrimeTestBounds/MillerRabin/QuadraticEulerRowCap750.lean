/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock750
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows750Upper : ℚ :=
  (130289062203 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks750Part0 ++ centerTicks750Part1 ++ centerTicks750Part2 ++ centerTicks750Part3 ++
    centerTicks750Part4 ++
    centerTicks750Part5 ++
    centerTicks750Part6 ++
    centerTicks750Part7 ++
    centerTicks750Part8 ++
    centerTicks750Part9 ++
    centerTicks750Part10 ++
    centerTicks750Part11 ++
    centerTicks750Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows750Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows750_upper_check :
    (centerRows750.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows750Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows750_actual_upper :
    (centerRows750.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows750Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows750 centerRows750Upper centerRows750_check
    centerRows750_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
