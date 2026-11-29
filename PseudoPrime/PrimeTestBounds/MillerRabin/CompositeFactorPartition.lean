/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
public import PseudoPrime.NumberTheory.PrimeFactorPairClassification

/-! # Factor patterns for the Miller–Rabin coefficient bounds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The input is a product of two distinct primes, ordered by size. -/
def SemiFactors (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q

/-- Some prime square divides the input. -/
def SquareFactor (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n

/-- The input has at least four prime factors counted with multiplicity. -/
def FourFactors (n : ℕ) : Prop :=
  4 ≤ ArithmeticFunction.cardFactors n

/-- The input is a squarefree three-prime product outside the uniform Korselt case. -/
def ThreeNonUKT (n : ℕ) : Prop :=
  Squarefree n ∧ n.primeFactors.card = 3 ∧ ¬UniformKorseltTriple n

/-- Every composite greater than one has one of the five witness factor patterns.
Separate square divisors first in the nonuniform case, then count the distinct primes. -/
theorem composite_factor_cases {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    SemiFactors n ∨ SquareFactor n ∨ FourFactors n ∨ ThreeNonUKT n ∨ UniformKorseltTriple n := by
  by_cases hu : UniformKorseltTriple n
  · exact Or.inr (Or.inr (Or.inr (Or.inr hu)))
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n
  · exact Or.inr (Or.inl hsq)
  by_cases h4 : 4 ≤ ArithmeticFunction.cardFactors n
  · exact Or.inr (Or.inr (Or.inl h4))
  have hsf : Squarefree n :=
    Nat.squarefree_iff_prime_squarefree.mpr (fun p hp h ↦ hsq ⟨p, hp, (pow_two p).symm ▸ h⟩)
  have hlist : n.primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList (Nat.ne_zero_of_lt hn)).mp hsf
  have heq : n.primeFactors.card = ArithmeticFunction.cardFactors n := by
    change n.primeFactorsList.toFinset.card = n.primeFactorsList.length
    exact List.toFinset_card_of_nodup hlist
  by_cases h3 : 3 ≤ ArithmeticFunction.cardFactors n
  · have hk : n.primeFactors.card = 3 := by
      rw [heq]
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h4)) h3
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsf, hk, hu⟩)))
  have hkpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
  have hkne : ArithmeticFunction.cardFactors n ≠ 1 := fun h ↦
    hc (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  have hk2 : 2 ≤ ArithmeticFunction.cardFactors n :=
    Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hkpos) hkne.symm)
  have hkeq : ArithmeticFunction.cardFactors n = 2 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h3)) hk2
  obtain ⟨p, q, hp, hq, hpq, hprod⟩ :=
    NumberTheory.exists_ordered_prime_pair_of_cardFactors_two hn hkeq
  rcases hpq.eq_or_lt with heq' | hlt
  · subst q
    exact False.elim (hsq ⟨p, hp, by rw [hprod, pow_two]⟩)
  exact Or.inl ⟨p, q, hp, hq, hlt, hprod⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
