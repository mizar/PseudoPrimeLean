/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141ResidualEndpoints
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

end PseudoPrime.PrimeTestBounds.MillerRabin
