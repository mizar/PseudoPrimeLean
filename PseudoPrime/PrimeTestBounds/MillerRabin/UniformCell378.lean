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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell378

/-! # Uniform Korselt coefficient cell with cutoff 378 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the cutoff-378 budget supplies coefficient 0.21 on this
closed interval. The prime gap gives a witness at most 373. -/
public theorem uniform_bound_433_to_449 :
    BoundOn UniformKorseltTriple (21 / 100) (433 / 10) (449 / 10) := by
  apply
    BoundOn.uniform_of_cutoff (X := 378) (B := 373) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper378
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 378 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 378 (449 / 10) (24085 / 10000) (7509337 / 1000000) (3060 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 378 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 378 k ≤
      4 * (49451 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper378 uniform_gamma_lower378
      uniform_reflected_lower378 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (378 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell09_principal) quarter_euler_cap378
      (uniform_abel_upper378 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
