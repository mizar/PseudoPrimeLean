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
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalLower97
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpper97
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # Uniform Korselt coefficient cell with cutoff 97 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction prefix through 31 stays within the witness cutoff 97. -/
private theorem prefix31_le97 (k : ℕ) (hk : k ∈ Finset.Ioc 0 31) : (k : ℝ) ≤ 97 := by
  have hk31 : (k : ℝ) ≤ (31 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk31.trans (by norm_num only [Nat.cast_ofNat])

/-- An odd uniform Korselt triple through logarithm 25.5 has a rejecting prime
at most 97 under GRH. The finite-support principal and Euler bounds absorb the
certified corrections at this fixed cutoff. -/
public theorem uniform_witness_97 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ ((51 / 2 : ℚ) : ℝ)) : HasRejectingPrime n 97 := by
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper97
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hb :
    quarterUniformBudget 97 (51 / 2) (19829 / 10000) (163731 / 50000) (7534 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 97 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 97 k ≤
      4 * (24403 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper97 uniform_gamma_lower97
      uniform_reflected_lower97 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (97 : ℝ)) hn ho hu hg (by norm_num only) hH hU (Finset.Ioc 0 31)
      prefix31_le97 (by simpa only [Nat.floor_ofNat] using uniform_principal_lower97)
      (by simpa only [Nat.floor_ofNat] using uniform_euler_lower97) uniform_principal_upper97 hb
  simpa only [Nat.cast_ofNat] using hw

/-- On the interval from log 24.5 to 25.5, the fixed cutoff 97 fits
coefficient 0.17 for uniform Korselt triples. -/
public theorem uniform_bound_245_to_255 :
    BoundOn UniformKorseltTriple (17 / 100) (49 / 2) (51 / 2) := by
  exact
    BoundOn.of_fixed (B := 97) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (fun _ hn ho _ hu hg hU ↦ uniform_witness_97 hn ho hu hg hU)

end PseudoPrime.PrimeTestBounds.MillerRabin
