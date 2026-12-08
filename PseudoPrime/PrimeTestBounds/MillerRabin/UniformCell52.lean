/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor52
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalLower52
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpper52
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma52
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 52 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction prefix through 31 stays within the witness cutoff 52. -/
private theorem prefix31_le52 (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 52 := by
  have hk31 : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk31.trans (by norm_num only [Nat.cast_ofNat])

/-- The finite-support principal bounds and Euler input at cutoff 52,
together with the certified corrections, give coefficient 0.16.
The prime gap rounds the cutoff down to 47. -/
public theorem uniform_bound_1715_to_1821 :
    BoundOn UniformKorseltTriple (4 / 25) (343 / 20) (1821 / 100) := by
  apply
    BoundOn.uniform_of_cutoff (X := 52) (B := 47) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper52
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 52 (1821 / 100) (17324 / 10000) (11501 / 5000) (1119 / 1000) -
        3 * quarterGammaFirstCorrection (Real.log 52 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 52 k ≤
      4 * (1689 / 1000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper52 uniform_gamma_lower52
      uniform_reflected_lower52 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (52 : ℝ)) hn ho hu hg (by norm_num only) hH hU (Finset.Ioc 0 31)
      prefix31_le52 (by simpa only [Nat.floor_ofNat] using uniform_principal_lower52)
      (by simpa only [Nat.floor_ofNat] using uniform_euler_lower52) uniform_principal_upper52 hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
