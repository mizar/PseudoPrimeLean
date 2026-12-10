/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor136To184
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalLower141
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpper141
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperMid
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 141 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Every index in the reflected prefix is within cutoff 141. -/
private theorem prefix_le (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 141 := by
  have h : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact h.trans (by norm_num only [Nat.cast_ofNat])

/-- The finite budget at cutoff 141 supplies a rejecting prime under GRH
for odd uniform Korselt triples through logarithm 30.68. -/
public theorem uniform_witness_141 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ ((767 / 25 : ℚ) : ℝ)) : HasRejectingPrime n 141 := by
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper141
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 141 (767 / 25) (21261 / 10000) (10087 / 2500) (5920 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 141 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 141 k ≤
      4 * (30371 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper141 uniform_gamma_lower141
      uniform_reflected_lower141 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (141 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) prefix_le quarter_principal_lower141_explicit
      quarter_euler_lower141_explicit quarter_principal_upper141_explicit hb
  simpa only [Nat.cast_ofNat] using hw

/-- The certified cutoff 141 and the prime gap to 139 give coefficient 0.18
on logarithms from 27.79 through 30.6 under GRH. -/
public theorem uniform_bound_2779_to_306 :
    BoundOn UniformKorseltTriple (9 / 50) (2779 / 100) (153 / 5) := by
  exact
    BoundOn.uniform_of_cutoff (X := 141) (B := 139) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel)
      (fun hn ho hu hg hU ↦
        uniform_witness_141 hn ho hu hg
          (hU.trans (by norm_num only [Rat.cast_div, Rat.cast_ofNat])))

end PseudoPrime.PrimeTestBounds.MillerRabin
