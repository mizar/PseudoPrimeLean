/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor97To109
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalLower109
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpper109
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 109 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction prefix through 31 stays within the witness cutoff 109. -/
private theorem prefix31_le109 (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 109 := by
  have hk31 : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk31.trans (by norm_num only [Nat.cast_ofNat])

/-- The finite-support principal bounds and Euler input at cutoff 109,
together with the certified corrections, give coefficient 0.17.
The prime gap rounds the cutoff to 109. -/
public theorem uniform_bound_255_to_274 :
    BoundOn UniformKorseltTriple (17 / 100) (51 / 2) (137 / 5) := by
  apply
    BoundOn.uniform_of_cutoff (X := 109) (B := 109) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper109
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 109 (137 / 5) (5119 / 2500) (35102 / 10000) (7 / 10) -
        3 * quarterGammaFirstCorrection (Real.log 109 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 109 k ≤
      4 * (26617 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper109 uniform_gamma_lower109
      uniform_reflected_lower109 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (109 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) prefix31_le109 quarter_principal_lower109_explicit
      quarter_euler_lower109_explicit quarter_principal_upper109_explicit hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
