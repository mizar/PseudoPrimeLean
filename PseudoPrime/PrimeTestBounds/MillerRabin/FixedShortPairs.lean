/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Grouping the direct sum by prime base and exponent -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A prime base p and a positive exponent e whose power lies in
the full direct range. This is the domain for local error checks. -/
def DirectPair (p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ p ^ e < 179872

/-- Sum over the exact prime-power enumeration with the base and
exponent available separately to the weight. -/
def directPairs {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) : R :=
  directPrimeSum (fun p ↦ f p 1) + ∑ x ∈ directPowers, f x.2 x.1

private theorem direct_pair_of_mem {x : ℕ × ℕ} (hx : x ∈ directPowers) : DirectPair x.2 x.1 := by
  obtain ⟨he, hp, hb⟩ := direct_power_spec hx
  exact ⟨hp, lt_of_lt_of_le (by decide : 0 < 2) he, hb⟩

private theorem direct_pair_one {p : ℕ} (hp : p ∈ (Finset.range 179872).filter Nat.Prime) :
    DirectPair p 1 := by
  obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hp
  exact
    ⟨hp, Nat.one_pos, by
      rw [pow_one]; exact Finset.mem_range.mp hb⟩

/-- If a weight agrees at every prime power, its paired and ordinary
enumerations coincide. This handles signed arithmetic weights exactly. -/
theorem direct_pairs_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (g : ℕ → ℕ → R)
    (h : ∀ p e, DirectPair p e → f (p ^ e) = g p e) : directSum f = directPairs g := by
  rw [directSum, directPairs, ← direct_prime_sum, ← direct_prime_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro p hp
    simpa only [pow_one] using h p 1 (direct_pair_one hp)
  · exact fun _ hx ↦ h _ _ (direct_pair_of_mem hx)

/-- Every local one-sided bound on the 16459 base-exponent pairs
transfers to the paired sum. No positivity of the weights is required. -/
theorem direct_pairs_mono {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : ℕ → ℕ → R} (h : ∀ p e, DirectPair p e → f p e ≤ g p e) :
    directPairs f ≤ directPairs g := by
  rw [directPairs, directPairs, ← direct_prime_sum, ← direct_prime_sum]
  exact
    add_le_add (Finset.sum_le_sum fun _ hp ↦ h _ _ (direct_pair_one hp))
      (Finset.sum_le_sum fun _ hx ↦ h _ _ (direct_pair_of_mem hx))

/-- Separate the common weight from the part contributed by covered
bases. Both terms use the same enumeration. -/
theorem direct_pairs_add {R : Type*} [AddCommMonoid R] (f g : ℕ → ℕ → R) :
    directPairs (fun p e ↦ f p e + g p e) = directPairs f + directPairs g := by
  simp only [directPairs, ← direct_prime_sum, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- Factor out a common scale from every paired contribution. -/
theorem direct_pairs_mul {R : Type*} [Semiring R] (c : R) (f : ℕ → ℕ → R) :
    directPairs (fun p e ↦ c * f p e) = c * directPairs f := by
  simp only [directPairs, ← direct_prime_sum, mul_add, Finset.mul_sum]

end PseudoPrime.PrimeTestBounds.MillerRabin
