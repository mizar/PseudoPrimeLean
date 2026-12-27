/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Sym.Card

/-! # Products of prime multisets modulo an integer -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- Equal products of multisets of primes have the same factors, including
multiplicity. Recover each multiset by normalized prime factorization. This
provides injectivity for prime-product counting with repeated factors. -/
theorem prime_multiset_prod_injective {s t : Multiset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (h : s.prod = t.prod) : s = t := by
  calc
    s = UniqueFactorizationMonoid.normalizedFactors s.prod :=
      (UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun p hp ↦ (hs p hp).prime)).symm
    _ = UniqueFactorizationMonoid.normalizedFactors t.prod := congrArg _ h
    _ = t := UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun p hp ↦ (ht p hp).prime)

/-- Prime multisets whose products are below the modulus are equal when their
products have equal residues. Recover the natural products from their residues,
then apply unique factorization. This supplies the injection into a residue subgroup. -/
theorem prime_multiset_prod_mod_injective {q : ℕ} [NeZero q] {s t : Multiset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) (hsq : s.prod < q) (htq : t.prod < q)
    (h : (s.prod : ZMod q) = (t.prod : ZMod q)) : s = t := by
  have he : s.prod = t.prod := by
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hsq, Nat.mod_eq_of_lt htq] using hv
  exact prime_multiset_prod_injective hs ht he

/-- The product of a multiset whose members have representatives in `H` has
a representative in `H`. Induction multiplies the representatives; this works
with repeated factors and includes the empty product. -/
theorem multiset_prod_mem_subgroup {q : ℕ} (H : Subgroup (ZMod q)ˣ) (s : Multiset ℕ)
    (hs : ∀ p ∈ s, ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (p : ZMod q)) :
    ∃ u : H, ((u : (ZMod q)ˣ) : ZMod q) = (s.prod : ℕ) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨⟨1, H.one_mem⟩, by simp only [Multiset.prod_zero, Units.val_one, Nat.cast_one]⟩
  | @cons p s ih =>
    obtain ⟨u, hu, he⟩ := hs p (Multiset.mem_cons_self p s)
    obtain ⟨v, hv⟩ := ih (fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
    refine ⟨⟨u * (v : (ZMod q)ˣ), H.mul_mem hu v.property⟩, ?_⟩
    rw [Units.val_mul, he, hv, Multiset.prod_cons, Nat.cast_mul]

end PseudoPrime.NumberTheory
