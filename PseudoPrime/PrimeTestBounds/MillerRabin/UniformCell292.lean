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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell292

/-! # Uniform Korselt coefficient cell with cutoff 292 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the cutoff-292 budget supplies coefficient 0.21 on this
closed interval. The prime gap gives a witness at most 283. -/
public theorem uniform_bound_375_to_40 : BoundOn UniformKorseltTriple (21 / 100) (75 / 2) (40) := by
  apply
    BoundOn.uniform_of_cutoff (X := 292) (B := 283) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  have hH :=
    uniform_reflected_upper292
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 292 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 292 (40) (23453 / 10000) (6755459 / 1000000) (3645 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 292 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 292 k ≤
      4 * (2718 / 625 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper292 uniform_gamma_lower292
      uniform_reflected_lower292 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (292 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell05_principal) quarter_euler_cap292
      (uniform_abel_upper292 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
