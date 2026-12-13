/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowBlock5000
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowSum

/-! # Scalar upper cap for a checked Euler-center block -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational upper cap, rounded outwards to twelve decimal places.
The next theorem certifies the exact endpoint sum, independently of generation.
This scalar is used when aggregating the actual Euler finite prefix. -/
def centerRows5000Upper : ℚ :=
  (16088017661 / 1000000000000)

/-- The checked block in its integer tick representation. -/
private noncomputable def capTicks : List EulerTickRow :=
  centerTicks5000Part0 ++ centerTicks5000Part1 ++ centerTicks5000Part2 ++ centerTicks5000Part3 ++
    centerTicks5000Part4 ++
    centerTicks5000Part5 ++
    centerTicks5000Part6 ++
    centerTicks5000Part7 ++
    centerTicks5000Part8 ++
    centerTicks5000Part9 ++
    centerTicks5000Part10

/-- Check the common log grid and the cap for the integer endpoint sum. -/
private theorem cap_check : eulerTickCapCheck capTicks centerRows5000Upper = true := by
  decide +kernel

/-- The integer sum certifies the upper cap for the decoded rational rows. -/
theorem centerRows5000_upper_check :
    (centerRows5000.map
          (fun r ↦ r.hi * AnalyticNumberTheory.Gamma.gammaFiniteEulerUpper r.ratios)).sum ≤
      centerRows5000Upper := by
  exact euler_tick_cap_sound cap_check

/-- The actual Mangoldt sum on the checked rows is below the certified cap.
Apply row soundness and the rational sum certificate. This is the real
upper-bound contribution of the block to the Euler-center prefix. -/
theorem centerRows5000_actual_upper :
    (centerRows5000.map
          (fun r ↦ AnalyticNumberTheory.Gamma.gammaResolventMangoldtWeight (r.p ^ (r.k + 1)))).sum ≤
      (centerRows5000Upper : ℝ) :=
  euler_rows_upper_of_rational_sum centerRows5000 centerRows5000Upper centerRows5000_check
    centerRows5000_upper_check

end PseudoPrime.PrimeTestBounds.MillerRabin
