/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock1250
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows1250Upper : ℚ :=
  (78265693643 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks1250Part0 ++ centerTicks1250Part1 ++ centerTicks1250Part2 ++ centerTicks1250Part3 ++
    centerTicks1250Part4 ++
    centerTicks1250Part5 ++
    centerTicks1250Part6 ++
    centerTicks1250Part7 ++
    centerTicks1250Part8 ++
    centerTicks1250Part9 ++
    centerTicks1250Part10 ++
    centerTicks1250Part11 ++
    centerTicks1250Part12

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows1250Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows1250_upper_check :
    (centerRows1250.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows1250Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows1250_actual_upper :
    (centerRows1250.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows1250Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows1250 centerRows1250Upper centerRows1250_check
    centerRows1250_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
