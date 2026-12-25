/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpTheta
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiPiecewiseMillion
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBound
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.Bound
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevThetaLeeNosal
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt1423toMillion
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevCounterexamples
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt81Million
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt94Million
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Completed comparator solutions for challenges on the Chebyshev ψ and θ functions.

OAI supplies the Riemann hypothesis for the global Lee–Nosal and sinc estimates.
The finite estimates and counterexamples are unconditional.
-/

@[expose] public section

namespace ComparatorChallenges.Chebyshev

/-- Every real `x ≥ 101` satisfies the Lee–Nosal bound
`|ψ(x) - x| / √x ≤ log x * (log x - log (log x)) / (8π)`.
The library theorem proves the bound using internally certified zero estimates.
See Lee and Nosal, https://arxiv.org/abs/2312.05628. -/
theorem psi_lee_nosal {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) :=
  PseudoPrime.AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hx

/-- Every real `x ≥ 2657` satisfies the Lee–Nosal bound
`|θ(x) - x| / √x ≤ log x * (log x - log (log x)) / (8π)`.
Apply the two-sided theta estimate obtained from the lower theta and upper psi bounds.
See Lee and Nosal, https://arxiv.org/abs/2312.05628. -/
theorem theta_lee_nosal {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) :=
  PseudoPrime.AnalyticNumberTheory.Arithmetic.theta_lee_nosal_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hx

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
          (8 * Real.pi)) :=
  PseudoPrime.AnalyticNumberTheory.RiemannZeta.psi_sinc_optimal_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hx

/-- For real `x ≥ 2657`, the normalized absolute θ error satisfies both the
Lee–Nosal bound minus 35 / 1000 and the logarithmic bound with constant 37 / 4.
Apply the simultaneous sinc estimate with the Riemann hypothesis. -/
theorem theta_sinc {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      min (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000)
        (Real.log x * (Real.log x - 4 * Real.log (Real.log x) + 37 / 4) / (8 * Real.pi)) :=
  PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.theta_sinc_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hx

/-- For real `x` in `[1423, 1000000]`, the normalized absolute ψ error is
at most `179 / 250`.
Divide the unconditional joint estimate by the positive square root. -/
theorem psi_error_le_716_million {x : ℝ} (hx : 1423 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (179 / 250 : ℝ) := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num only) hx
  exact
    (div_le_iff₀ (Real.sqrt_pos.mpr hp)).2
      (PseudoPrime.AnalyticNumberTheory.JointChebyshev.psi_716_million hx hx')

/-- For real `x` in `[2657, 1000000]`, the normalized absolute θ error is
at most `969 / 500`.
Divide the unconditional joint estimate by the positive square root. -/
theorem theta_error_le_1938_million {x : ℝ} (hx : 2657 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤ (969 / 500 : ℝ) := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num only) hx
  exact
    (div_le_iff₀ (Real.sqrt_pos.mpr hp)).2
      (PseudoPrime.AnalyticNumberTheory.JointChebyshev.theta_1938_million hx hx')

/-- For real `x` in `[101, 1000000]`, the normalized absolute ψ error is
at most the Lee–Nosal coefficient minus `299 / 10000`.
Apply the unconditional finite estimate with its full margin. -/
theorem psi_lee_nosal_margin_million {x : ℝ} (hx : 101 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 299 / 10000 := by
  exact PseudoPrime.AnalyticNumberTheory.Arithmetic.psi_normalized_margin_million hx hx'

/-- For real `x` in `[2657, 1000000]`, the normalized absolute θ error is
at most the Lee–Nosal coefficient minus `35 / 1000`.
Apply the unconditional finite estimate with its full margin. -/
theorem theta_lee_nosal_margin_million {x : ℝ} (hx : 2657 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000 := by
  exact PseudoPrime.AnalyticNumberTheory.JointChebyshev.theta_margin_million hx hx'

/-- For every real `x` with `1423 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`4 / 5`. Divide the existing unconditional square-root error bound by the positive square root. -/
theorem psi_error_le_four_fifths_million {x : ℝ} (hx : 1423 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (4 / 5 : ℝ) :=
  PseudoPrime.AnalyticNumberTheory.Arithmetic.psi_error_le_four_fifths_million hx hx'

/-- For every real `x` with `17 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`81 / 100`. This unconditional finite-range bound is proved in the comparator solution. -/
theorem psi_error_le_eighty_one_percent_million {x : ℝ} (hx : 17 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (81 / 100 : ℝ) := by
  exact PseudoPrime.AnalyticNumberTheory.Arithmetic.psi81_million hx hx'

/-- For every real `x` with `11 ≤ x ≤ 1000000`, the normalized Chebyshev ψ error is at most
`47 / 50`. This unconditional finite-range bound is proved in the comparator solution. -/
theorem psi_error_le_ninety_four_percent_million {x : ℝ} (hx : 11 ≤ x) (hx' : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (47 / 50 : ℝ) := by
  exact PseudoPrime.AnalyticNumberTheory.Arithmetic.psi94_million hx hx'

/-- At `x = 1422.99`, the normalized Chebyshev ψ error is strictly greater than `4 / 5`.
The proof uses a kernel-checked least-common-multiple bound and rational bounds on log and sqrt. -/
theorem psi_error_lower_counterexample :
    |Chebyshev.psi (142299 / 100) - 142299 / 100| / Real.sqrt (142299 / 100) > (4 / 5 : ℝ) :=
  PseudoPrime.AnalyticNumberTheory.Arithmetic.psi_error_lower_counterexample

/-- At `x = 16.99`, the normalized Chebyshev ψ error exceeds `81 / 100`.
The proof uses a kernel-checked least-common-multiple bound and rational bounds on log and sqrt. -/
theorem psi_error_81_lower_counterexample :
    |Chebyshev.psi (1699 / 100) - 1699 / 100| / Real.sqrt (1699 / 100) > (81 / 100 : ℝ) :=
  PseudoPrime.AnalyticNumberTheory.Arithmetic.psi_error_81_lower_counterexample

end ComparatorChallenges.Chebyshev
