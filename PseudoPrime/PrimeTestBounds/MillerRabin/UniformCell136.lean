/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor136To184
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalLower136
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalAbelInputs
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 136 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every index in the reflected prefix is within cutoff 136. -/
private theorem prefix_le (k : ℕ) (hk : k ∈ Finset.Ioc 0 37) : (k : ℝ) ≤ 136 := by
  have h : (k : ℝ) ≤ (37 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact h.trans (by norm_num only [Nat.cast_ofNat])

/-- The certified finite budget and the prime gap to 131 give the
stated coefficient on this closed interval for uniform Korselt triples under GRH. -/
public theorem uniform_bound_274_to_2779 :
    BoundOn UniformKorseltTriple (9 / 50) (137 / 5) (2779 / 100) := by
  apply
    BoundOn.uniform_of_cutoff (X := 136) (B := 131) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper136
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 136 (2779 / 100) (21019 / 10000) (5109298 / 1000000) (6051 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 136 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 37, refinedDualWeight 136 k ≤
      4 * (29419 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper136 uniform_gamma_lower136
      uniform_reflected_lower136 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (136 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 37) prefix_le (by simpa only [Nat.floor_ofNat] using uniform_principal_lower136)
      (by simpa only [Nat.floor_ofNat] using uniform_euler_lower136)
      (uniform_abel_upper136 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
