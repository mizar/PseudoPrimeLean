/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Challenges on the Chebyshev ψ and θ functions

These challenges state bounds for the Chebyshev ψ and θ functions whose solutions are complete.
Each declaration specifies its assumptions and range.
-/

@[expose] public section

namespace ComparatorChallenges.Chebyshev

/-- Every real `x ≥ 101` satisfies the Lee–Nosal bound
`|ψ(x) - x| / √x ≤ log x * (log x - log (log x)) / (8π)`.
This is the challenge statement; the separate solution supplies its proof.
See Lee and Nosal, https://arxiv.org/abs/2312.05628. -/
theorem psi_lee_nosal {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  sorry

/-- Every real `x ≥ 2657` satisfies the Lee–Nosal bound
`|θ(x) - x| / √x ≤ log x * (log x - log (log x)) / (8π)`.
This is the challenge statement; the separate solution supplies its proof.
See Lee and Nosal, https://arxiv.org/abs/2312.05628. -/
theorem theta_lee_nosal {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  sorry

/-- For every real `x ≥ 101`, the normalized absolute ψ error satisfies both the
Lee–Nosal bound with the optimal saving from the left limit at 223 and the
logarithmic bound with the least admissible additive constant. Both are sharp at that limit. -/
theorem psi_sinc {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min
        (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) -
          (Real.log 223 * (Real.log 223 - Real.log (Real.log 223)) / (8 * Real.pi) -
            (223 - Chebyshev.psi 222) / Real.sqrt 223))
        (Real.log x *
            (Real.log x - 4 * Real.log (Real.log x) +
              (3 * Real.log (Real.log 223) -
                8 * Real.pi *
                    (Real.log 223 * (Real.log 223 - Real.log (Real.log 223)) / (8 * Real.pi) -
                      (223 - Chebyshev.psi 222) / Real.sqrt 223) /
                  Real.log 223)) /
          (8 * Real.pi)) := by
  sorry

/-- For real `x ≥ 2657`, the normalized absolute θ error satisfies both the
Lee–Nosal bound minus 35 / 1000 and the logarithmic bound with constant 37 / 4.
The minimum records the stronger bound at each argument. -/
theorem theta_sinc {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      min (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000)
        (Real.log x * (Real.log x - 4 * Real.log (Real.log x) + 37 / 4) / (8 * Real.pi)) := by
  sorry

/-- For real `x` in `[1423, 1000000]`, the normalized absolute ψ error is
at most `179 / 250`.
The solution proves this finite bound without assuming RH. -/
theorem psi_error_le_716_million {x : ℝ} (hx : 1423 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (179 / 250 : ℝ) := by
  sorry

/-- For real `x` in `[2657, 1000000]`, the normalized absolute θ error is
at most `969 / 500`.
The solution proves this finite bound without assuming RH. -/
theorem theta_error_le_1938_million {x : ℝ} (hx : 2657 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤ (969 / 500 : ℝ) := by
  sorry

/-- For real `x` in `[101, 1000000]`, the normalized absolute ψ error is
at most the Lee–Nosal coefficient minus `299 / 10000`.
The solution proves this finite bound without assuming RH. -/
theorem psi_lee_nosal_margin_million {x : ℝ} (hx : 101 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 299 / 10000 := by
  sorry

/-- For real `x` in `[2657, 1000000]`, the normalized absolute θ error is
at most the Lee–Nosal coefficient minus `35 / 1000`.
The solution proves this finite bound without assuming RH. -/
theorem theta_lee_nosal_margin_million {x : ℝ} (hx : 2657 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000 := by
  sorry

/-- For every real `x` with `1423 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`4 / 5`. This unconditional finite-range bound is proved in the comparator solution. -/
theorem psi_error_le_four_fifths_million {x : ℝ} (hx : 1423 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (4 / 5 : ℝ) := by
  sorry

/-- For every real `x` with `17 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`81 / 100`. This unconditional finite-range bound is proved in the comparator solution. -/
theorem psi_error_le_eighty_one_percent_million {x : ℝ} (hx : 17 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (81 / 100 : ℝ) := by
  sorry

/-- For every real `x` with `11 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`47 / 50`. This unconditional finite-range bound is proved in the comparator solution. -/
theorem psi_error_le_ninety_four_percent_million {x : ℝ} (hx : 11 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (47 / 50 : ℝ) := by
  sorry

/-- At `x = 1422.99`, the normalized Chebyshev ψ error is strictly greater than `4 / 5`.
The rational argument is exact and lies below the proposed lower endpoint. -/
theorem psi_error_lower_counterexample :
    |Chebyshev.psi (142299 / 100) - 142299 / 100| / Real.sqrt (142299 / 100) > (4 / 5 : ℝ) := by
  sorry

/-- At `x = 16.99`, the normalized Chebyshev ψ error exceeds `81 / 100`.
The argument is an exact rational number below the proposed lower endpoint. -/
theorem psi_error_81_lower_counterexample :
    |Chebyshev.psi (1699 / 100) - 1699 / 100| / Real.sqrt (1699 / 100) > (81 / 100 : ℝ) := by
  sorry

end ComparatorChallenges.Chebyshev
