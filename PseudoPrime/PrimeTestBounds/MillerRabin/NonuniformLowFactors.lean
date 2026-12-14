/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition

/-! # Excluding the uniform class for low-factor composites -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A distinct-prime semiprime has two prime factors and so cannot be uniform. -/
public theorem not_uniform_of_semiFactors (n : ℕ) (hs : SemiFactors n) :
    ¬UniformKorseltTriple n := by
  obtain ⟨p, q, hp, hq, hpq, hprod⟩ := hs
  have hcard : n.primeFactors.card = 2 := by
    rw [hprod, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simpa only [Finset.singleton_union] using Finset.card_pair hpq.ne
  intro h
  have ha := h.2.1
  rw [hcard] at ha
  norm_num only at ha

/-- An input with a prime-square divisor cannot be a squarefree uniform triple. -/
public theorem not_uniform_of_squareFactor (n : ℕ) (hs : SquareFactor n) :
    ¬UniformKorseltTriple n := by
  obtain ⟨p, hp, hd⟩ := hs
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h.1 p hp) (by simpa only [pow_two] using hd)

end PseudoPrime.PrimeTestBounds.MillerRabin
