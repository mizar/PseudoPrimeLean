/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock1750
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows1750Upper : ℚ :=
  (27594394493 / 500000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks1750Part0 ++ centerTicks1750Part1 ++ centerTicks1750Part2 ++ centerTicks1750Part3 ++
    centerTicks1750Part4 ++
    centerTicks1750Part5 ++
    centerTicks1750Part6 ++
    centerTicks1750Part7 ++
    centerTicks1750Part8 ++
    centerTicks1750Part9 ++
    centerTicks1750Part10 ++
    centerTicks1750Part11 ++
    centerTicks1750Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows1750Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows1750_upper_check :
    (centerRows1750.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows1750Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows1750_actual_upper :
    (centerRows1750.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows1750Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows1750 centerRows1750Upper centerRows1750_check
    centerRows1750_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
