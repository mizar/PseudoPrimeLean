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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell411

/-! # Uniform Korselt coefficient cell with cutoff 411 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the cutoff-411 budget supplies coefficient 0.21 on this
closed interval. The prime gap gives a witness at most 409. -/
public theorem uniform_bound_449_to_466 :
    BoundOn UniformKorseltTriple (21 / 100) (449 / 10) (233 / 5) := by
  apply
    BoundOn.uniform_of_cutoff (X := 411) (B := 409) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper411
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 411 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 411 (233 / 5) (24314 / 10000) (7778926 / 1000000) (2891 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 411 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 411 k ≤
      4 * (51479 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper411 uniform_gamma_lower411
      uniform_reflected_lower411 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (411 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell10_principal) quarter_euler_cap411
      (uniform_abel_upper411 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
