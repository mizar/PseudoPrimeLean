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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell350

/-! # Uniform Korselt coefficient cell with cutoff 350 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the cutoff-350 budget supplies coefficient 0.21 on this
closed interval. The prime gap gives a witness at most 349. -/
public theorem uniform_bound_416_to_433 :
    BoundOn UniformKorseltTriple (21 / 100) (208 / 5) (433 / 10) := by
  apply
    BoundOn.uniform_of_cutoff (X := 350) (B := 349) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper350
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 350 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 350 (433 / 10) (23898 / 10000) (7272617 / 1000000) (3225 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 350 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 350 k ≤
      4 * (2969 / 625 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper350 uniform_gamma_lower350
      uniform_reflected_lower350 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (350 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell08_principal) quarter_euler_cap350
      (uniform_abel_upper350 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
