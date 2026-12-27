/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.WitnessSubgroup

/-!
# Prime-factor cases for composite moduli
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/--
Every composite natural modulus greater than one has a prime-square divisor or two distinct prime
divisors whose product divides it. This elementary split selects the appropriate subgroup
construction below and does not assume that `n` is squarefree.
-/
theorem prime_square_or_distinct_primes_dvd {n : ℕ} (hn : 1 < n) (hnComposite : ¬Nat.Prime n) :
    (∃ q : ℕ, Nat.Prime q ∧ q ^ 2 ∣ n) ∨
      (∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q ≠ r ∧ q * r ∣ n) := by
  have hnNeOne : n ≠ 1 := Nat.ne_of_gt hn
  obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hnNeOne
  obtain ⟨m, rfl⟩ := hqdiv
  by_cases hqm : q ∣ m
  · refine Or.inl ⟨q, hq, ?_⟩
    rw [pow_two]
    exact Nat.mul_dvd_mul_left q hqm
  · have hmNeOne : m ≠ 1 := by
      intro hm
      apply hnComposite
      rw [hm, Nat.mul_one]
      exact hq
    obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd hmNeOne
    apply Or.inr
    refine ⟨q, r, hq, hr, ?_, ?_⟩
    · intro hqr
      apply hqm
      rw [hqr]
      exact hrdiv
    · exact Nat.mul_dvd_mul_left q hrdiv

/-- An odd modulus has no even prime divisor; used for each factor in the two subgroup branches. -/
private theorem odd_prime_factor_ne_two {n q : ℕ} (hnOdd : Odd n) (hq : Nat.Prime q)
    (hqdiv : q ∣ n) : q ≠ 2 := by
  intro hqEq
  subst q
  exact (Nat.not_even_iff_odd.mpr hnOdd) (even_iff_two_dvd.mpr hqdiv)

/-- For odd composite `n > 1`, some proper subgroup of `(ZMod n)ˣ` contains a unit
representative of every canonical strong-test pass. If a prime square divides `n`, use
`fermatSubgroup`; otherwise two distinct prime divisors give a proper `signSubgroup`.
This is the subgroup interface consumed by witness bounds. -/
theorem exists_proper_subgroup_strongMR {n : ℕ} (hn : 1 < n) (hnOdd : Odd n)
    (hnComposite : ¬Nat.Prime n) :
    ∃ H : Subgroup (ZMod n)ˣ,
      H ≠ ⊤ ∧
        ∀ x : ZMod n, StrongMillerRabinPass n x → ∃ u : (ZMod n)ˣ, u ∈ H ∧ (u : ZMod n) = x := by
  rcases prime_square_or_distinct_primes_dvd hn hnComposite with hsquare | hdifferent
  · obtain ⟨q, hq, hq2div⟩ := hsquare
    have hqdiv : q ∣ n := dvd_trans (by exact ⟨q, by rw [pow_two]⟩) hq2div
    have hq2 := odd_prime_factor_ne_two hnOdd hq hqdiv
    refine ⟨fermatSubgroup n, fermatSubgroup_ne_top_of_prime_square_dvd hn hq hq2 hq2div, ?_⟩
    intro x hpass
    exact strongMillerRabinPass_mem_fermatSubgroup hn hnOdd hpass
  · obtain ⟨q, r, hq, hr, hqr, hdiv⟩ := hdifferent
    have hqdiv : q ∣ n := dvd_trans ⟨r, rfl⟩ hdiv
    have hq2 := odd_prime_factor_ne_two hnOdd hq hqdiv
    let H := signSubgroup n (2 ^ (padicValNat 2 (q - 1) - 1) * Nat.divMaxPow (n - 1) 2)
    refine ⟨H, signSubgroup_ne_top_of_distinct_prime_dvd hn hnOdd hq hr hqr hdiv, ?_⟩
    intro x hpass
    exact strongMillerRabinPass_mem_signSubgroup hn hnOdd hpass hq (hq.odd_of_ne_two hq2) hqdiv

end PseudoPrime.PrimeTest
