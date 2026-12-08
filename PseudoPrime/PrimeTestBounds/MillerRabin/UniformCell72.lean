/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalLower72
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpper72
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 72 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction prefix through 31 stays within the witness cutoff 72. -/
private theorem prefix31_le72 (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 72 := by
  have hk31 : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk31.trans (by norm_num only [Nat.cast_ofNat])

/-- The finite-support principal bounds and Euler input at cutoff 72,
together with the certified corrections, give coefficient 0.16.
The prime gap rounds the cutoff down to 71. -/
public theorem uniform_bound_21104_to_2225 :
    BoundOn UniformKorseltTriple (4 / 25) (2638 / 125) (89 / 4) := by
  apply
    BoundOn.uniform_of_cutoff (X := 72) (B := 71) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper72
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 72 (89 / 4) (18754 / 10000) (69333 / 25000) (9115 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 72 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 72 k ≤
      4 * (20692 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper72 uniform_gamma_lower72
      uniform_reflected_lower72 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (72 : ℝ)) hn ho hu hg (by norm_num only) hH hU (Finset.Ioc 0 31)
      prefix31_le72 (by simpa only [Nat.floor_ofNat] using uniform_principal_lower72)
      (by simpa only [Nat.floor_ofNat] using uniform_euler_lower72) uniform_principal_upper72 hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
