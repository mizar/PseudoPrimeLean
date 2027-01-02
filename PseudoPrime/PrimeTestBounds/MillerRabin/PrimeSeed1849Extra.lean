/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed1849Data
public import PseudoPrime.NumberTheory.FactorialPrimeCheck

/-! # Primality of the additional labels through 1849 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check that a label is prime and belongs to the extra interval `(373, 1849]`.
The shared factorial covers every label in this interval. Each chunk checks
the bounds and the primality predicate independently of the supplied data. -/
private def primeSeed1849Flag (p : ℕ) : Bool :=
  NumberTheory.factorialPrimeCheck 43 p && decide (373 < p ∧ p ≤ 1849)

/-- Every added label is prime, strictly above 373 and at most 1849.
A single kernel check with cutoff 43 verifies all labels for the extended sieve. -/
theorem primeSeed1849Extra_prime : ∀ p ∈ primeSeed1849Extra, p.Prime ∧ 373 < p ∧ p ≤ 1849 := by
  have hall : primeSeed1849Extra.all primeSeed1849Flag = true := by decide +kernel
  intro p hp
  obtain ⟨hprime, hbounds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
  exact ⟨(NumberTheory.factorialPrimeCheck_iff 43 p).mp hprime, of_decide_eq_true hbounds⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
