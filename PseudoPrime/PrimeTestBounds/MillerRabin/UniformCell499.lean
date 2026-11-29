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
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformCell499

/-! # Uniform Korselt coefficient cell with cutoff 499 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the certified cutoff 499 supplies a rejecting prime for an odd
uniform Korselt triple up to log input 257 / 5, independently of a coefficient. -/
public theorem uniform_raw_499 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hU : Real.log n ≤ (257 / 5 : ℝ)) : HasRejectingPrime n 499 := by
  have hH :=
    uniform_reflected_upper499
      (quarter_moment_bounds_of_integrals hg.riemann quarter_moment_integral_bounds)
  have ht : ∀ k ∈ Finset.Ioc (0 : ℕ) 31, (k : ℝ) ≤ 499 := fun k hk ↦
    ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hk).2).trans (by norm_num only [Nat.cast_ofNat])
  have hb :
    quarterUniformBudget 499 (257 / 5) (24796 / 10000) (8455202 / 1000000) (2531 / 10000) -
        3 * quarterGammaFirstCorrection (Real.log 499 + 21 / 8) -
        4 * ∑ k ∈ Finset.Ioc 0 31, refinedDualWeight 499 k ≤
      4 * (57287 / 10000 : ℝ) :=
    uniform_finite_budget_le (by norm_num only) uniform_conductor_upper499 uniform_gamma_lower499
      uniform_reflected_lower499 (by norm_num only)
  have hw :=
    uniform_bounds_prefix_raw (X := (499 : ℝ)) hn ho hu hg (by norm_num only) hH hU
      (Finset.Ioc 0 31) ht (le_of_lt target028_cell12_principal) quarter_euler_cap499
      (uniform_abel_upper499 hg.riemann) hb
  simpa only [Nat.cast_ofNat] using hw

/-- Under GRH, the cutoff-499 certificate proves coefficient 0.23 for uniform
Korselt triples on this closed cell, with a prime witness at most 499. -/
public theorem uniform_bound_466_to_514 :
    BoundOn UniformKorseltTriple (23 / 100) (466 / 10) (514 / 10) := by
  apply
    BoundOn.uniform_of_cutoff (X := 499) (B := 499) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]) (by decide +kernel)
  intro n hn ho hu hg hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hU
  exact uniform_raw_499 hn ho hu hg hU

end PseudoPrime.PrimeTestBounds.MillerRabin
