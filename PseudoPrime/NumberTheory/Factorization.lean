/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Factorization lemmas for nonsquare moduli

This file isolates the elementary factorization input needed for the composite-modulus Jacobi
construction: a nonzero nonsquare has a prime factor occurring to an odd exponent.
-/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- A nonzero nonsquare has a prime factor whose factorization exponent is odd.
If every exponent were even, halving the exponents in the prime-factor product would construct a
square root. This supplies the distinguished prime for the CRT Jacobi numerator construction. -/
theorem exists_prime_odd_factorization_of_not_square {r : ℕ} (hr0 : r ≠ 0) (hns : ¬IsSquare r) :
    ∃ p ∈ r.primeFactors, Odd (r.factorization p) := by
  by_contra hexists
  push Not at hexists
  let s := ∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2)
  apply hns
  refine ⟨s, ?_⟩
  rw [Nat.prod_primeFactors_pow_factorization hr0]
  simp only [s]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have heven : Even (r.factorization p) := Nat.not_odd_iff_even.mp (hexists p hp)
  obtain ⟨k, hk⟩ := heven
  rw [← pow_add]
  congr 1
  have hdiv : (k + k) / 2 = k := by
    rw [← two_mul k]
    exact Nat.mul_div_right k (m := 2) (by decide)
  rw [hk]
  rw [hdiv]

/-- Distinct members of a natural number's prime-factor finset are pairwise coprime. -/
theorem primeFactors_pairwise_coprime (r : ℕ) :
    Set.Pairwise (↑r.primeFactors : Set ℕ) (Function.onFun Nat.Coprime fun p => p) := by
  intro p hp q hq hpq
  exact
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr
      hpq

end PseudoPrime.NumberTheory
