/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141ResidualEndpoints
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK156ResidualRange
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness

/-! # Direct middle witnesses for uniform Korselt triples -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Use the ordered odd prime factors of a uniform triple in a proof of a
rejecting prime. The local instances serve both middle kernels. -/
public theorem uniform_gaussian_witness_from_factors {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n)
    (h :
      ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
        [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)],
        n = p * q * r → Odd p → Odd q → Odd r → HasRejectingPrime n X) :
    HasRejectingPrime n X :=
  uniform_witness_from_factors hn ho hu h

/-- K141 supplies a rejecting prime within the Gaussian cutoff for odd uniform
Korselt triples with logarithm in the first middle interval. -/
public theorem uniform_gaussian_witness_k141 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (42410 : ℝ) 400000) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  have h : HasRejectingPrime n ((gaussianDirectScale * Real.log n) ^ 2) :=
    uniform_gaussian_witness_from_factors hn ho hu
      (fun hprod hp hq hr ↦ middle_k141_direct_witness hGRH hn ho hu hprod hp hq hr hL)
  exact h.mono (gaussian_direct_cutoff hL.1)

/-- The direct Gaussian cutoff contains a rejecting prime for every odd
uniform Korselt triple in the middle input range under GRH. -/
public theorem uniform_gaussian_witness_middle {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (42410 : ℝ) 7000000) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  by_cases h : Real.log n ≤ 400000
  · exact uniform_gaussian_witness_k141 hn ho hu hGRH ⟨hL.1, h⟩
  · have hw : HasRejectingPrime n ((gaussianDirectScale * Real.log n) ^ 2) :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k156_direct_witness hGRH hn ho hu hprod hp hq hr ⟨le_of_not_ge h, hL.2⟩)
    exact hw.mono (gaussian_direct_cutoff hL.1)

end PseudoPrime.PrimeTestBounds.MillerRabin
