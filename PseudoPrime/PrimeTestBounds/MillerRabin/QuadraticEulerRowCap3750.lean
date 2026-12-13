/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock3750
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows3750Upper : ℚ :=
  (25108781667 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks3750Part0 ++ centerTicks3750Part1 ++ centerTicks3750Part2 ++ centerTicks3750Part3 ++
    centerTicks3750Part4 ++
    centerTicks3750Part5 ++
    centerTicks3750Part6 ++
    centerTicks3750Part7 ++
    centerTicks3750Part8 ++
    centerTicks3750Part9 ++
    centerTicks3750Part10 ++
    centerTicks3750Part11 ++
    centerTicks3750Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows3750Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows3750_upper_check :
    (centerRows3750.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows3750Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows3750_actual_upper :
    (centerRows3750.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows3750Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows3750 centerRows3750Upper centerRows3750_check
    centerRows3750_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
