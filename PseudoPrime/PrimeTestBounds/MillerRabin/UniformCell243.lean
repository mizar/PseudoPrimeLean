/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFiniteBudgetScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor243To411
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperMid
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalAbelInputs
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell243

/-! # Uniform Korselt coefficient cell with cutoff 243 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the cutoff-243 budget supplies coefficient 0.21 on this
closed interval. The prime gap gives a witness at most 241. -/
public theorem uniform_bound_346_to_375 :
    BoundOn UniformKorseltTriple (21 / 100) (173 / 5) (75 / 2) := by
  apply
    BoundOn.uniform_of_cutoff (X := 243) (B := 241) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper243
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 243 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 243 (75 / 2) (22951 / 10000) (6284965 / 1000000) (4123 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 243 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 243 k ≤
      4 * (4067 / 1000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper243 uniform_gamma_lower243
      uniform_reflected_lower243 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (243 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht quarter_principal_lower243_explicit quarter_euler_lower243_explicit
      (uniform_abel_upper243 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
