/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalLower56
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpper56
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalFineLower56
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 56 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction prefix through 31 stays within the witness cutoff 56. -/
private theorem prefix31_le56 (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 56 := by
  have hk31 : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk31.trans (by norm_num only [Nat.cast_ofNat])

/-- The finite-support principal bounds and Euler input at cutoff 56,
together with the certified corrections, give coefficient 0.16.
The prime gap rounds the cutoff to 53. -/
public theorem uniform_bound_1821_to_1921 :
    BoundOn UniformKorseltTriple (4 / 25) (1821 / 100) (1921 / 100) := by
  apply
    BoundOn.uniform_of_cutoff (X := 56) (B := 53) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper56
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 56 (1921 / 100) (3529 / 2000) (2415 / 1000) (107 / 100) -
        3 * quarterGammaFirstCorrection (Real.log 56 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 56 k ≤
      4 * (17679 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper56 uniform_gamma_lower56
      uniform_reflected_lower56 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (56 : ℝ)) hn ho hu hg (by norm_num only) hH hU (Finset.Ioc 0 31)
      prefix31_le56 quarter_principal_fine_lower56_explicit quarter_euler_lower56_explicit
      quarter_principal_upper56_explicit hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
