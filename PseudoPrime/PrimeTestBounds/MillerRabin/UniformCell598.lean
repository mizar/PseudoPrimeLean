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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell598

/-! # Uniform Korselt coefficient cell with cutoff 598 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the certified cutoff 598 supplies a rejecting prime for an odd
uniform Korselt triple up to log input 277 / 5, independently of a coefficient. -/
public theorem uniform_raw_598 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ (277 / 5 : ℝ)) : HasRejectingPrime n 598 := by
  have hH :=
    uniform_reflected_upper598
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 598 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 598 (277 / 5) (25149 / 10000) (9155529 / 1000000) (2234 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 598 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 598 k ≤
      4 * (62349 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper598 uniform_gamma_lower598
      uniform_reflected_lower598 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (598 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell14_principal) quarter_euler_cap598
      (uniform_abel_upper598 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

/-- Under GRH, the cutoff-598 certificate proves coefficient 0.23 for uniform
Korselt triples on this closed cell, with a prime witness at most 593. -/
public theorem uniform_bound_514_to_554 :
    BoundOn UniformKorseltTriple (23 / 100) (514 / 10) (554 / 10) := by
  apply
    BoundOn.uniform_of_cutoff (X := 598) (B := 593) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  exact uniform_raw_598 hn ho hu hg hU

end PseudoPrime.PrimeTestBounds.MillerRabin
