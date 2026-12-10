/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor136To184
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalLower184
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpper184
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperMid
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 184 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every index in the reflected prefix is within cutoff 184. -/
private theorem prefix_le (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 184 := by
  have h : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact h.trans (by norm_num only [Nat.cast_ofNat])

/-- The cutoff-184 budget gives a prime rejecting base for odd uniform
Korselt triples with log at most 34.6 under GRH. -/
public theorem uniform_witness_184 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ ((173 / 5 : ℚ) : ℝ)) : HasRejectingPrime n 184 := by
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper184
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 184 (173 / 5) (11057 / 5000) (9297 / 2000) (4970 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 184 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 184 k ≤
      4 * (2191 / 625 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper184 uniform_gamma_lower184
      uniform_reflected_lower184 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (184 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) prefix_le quarter_principal_lower184_explicit
      quarter_euler_lower184_explicit quarter_principal_upper184_explicit hb
  simpa only [Nat.cast_ofNat] using hw

/-- The cutoff 184 and the prime gap to 181 give coefficient 0.20 on the
closed logarithmic interval from 30.6 through 34.6 for uniform Korselt triples. -/
public theorem uniform_bound_306_to_346 :
    BoundOn UniformKorseltTriple (1 / 5) (153 / 5) (173 / 5) := by
  exact
    BoundOn.uniform_of_cutoff (X := 184) (B := 181) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) uniform_witness_184

end PseudoPrime.PrimeTestBounds.MillerRabin
