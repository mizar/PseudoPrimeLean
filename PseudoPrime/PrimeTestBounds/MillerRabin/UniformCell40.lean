/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEuler40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpper40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalLower40
import PseudoPrime.PrimeTestBounds.MillerRabin.Uniform40ConductorMoment
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentIntegralCaps

/-! # First uniform Korselt cell at cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite budget uses all reflected summands through 37, which are
inside the witness cutoff 40. -/
private theorem prefix37_le40 (k : ℕ) (hk : k ∈ Finset.Ioc 0 37) : (k : ℝ) ≤ 40 := by
  have hk37 : (k : ℝ) ≤ (37 : ℕ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
  exact hk37.trans (by norm_num only [Nat.cast_ofNat])

/-- The certified scalar input values at cutoff 40 satisfy the required budget.
The exact rational comparison retains the first Gamma pole and reflected prefix. -/
private theorem budget40 (hD : (497 / 1000 : ℝ) ≤ ∑ k ∈ Finset.Ioc 0 37, refinedDualWeight 40 k) :
    quarterUniformBudget 40 (3279 / 200) (15992 / 10000) (4919 / 2500) (13173 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 40 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 37, refinedDualWeight 40 k ≤
      4 * (5641 / 4000 : ℝ) := by
  exact
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper40 uniform_gamma_lower40 hD
      (by norm_num only)

/-- The certified cutoff-40 budget gives coefficient 0.16 on [15.21, 16.395]
for uniform Korselt triples under GRH. The prime gap rounds the cutoff to 37. -/
public theorem uniform_bound_1521_to_16395 :
    BoundOn UniformKorseltTriple (4 / 25) (1521 / 100) (3279 / 200) := by
  apply
    BoundOn.uniform_of_cutoff (X := 40) (B := 37) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform40_reflected
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have hw :=
    uniform_bounds_prefix_raw (X := (40 : ℝ)) hn ho hu hg (by norm_num only) hH hU (Finset.Ioc 0 37)
      prefix37_le40 (by simpa only [Nat.floor_ofNat] using uniform_principal_lower40)
      (by simpa only [Nat.floor_ofNat] using uniform_euler_lower40) uniform_principal_upper40
      (budget40 uniform_reflected_lower40)
  simpa only [Nat.cast_ofNat] using hw

/-- The finite classification and the first cutoff cell overlap
and cover all uniform Korselt triples with logarithm from 8 through 16.395. -/
public theorem uniform_bound_8_to_16395 : BoundOn UniformKorseltTriple (4 / 25) 8 (3279 / 200) := by
  exact uniform_bound_8_to_1524.join uniform_bound_1521_to_16395 (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
