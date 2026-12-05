/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature

/-! # Finite certificates for short-interval Carmichael products -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A certificate for a product of distinct primes from one progression and
one Legendre sign class. The subset `S` has at least two primes, each of the
form `d * k + 1` with `d ∣ D`. Their product is one modulo `D`. The residue
and size conditions permit extending the sign agreement on prime bases to
all positive bases through `B`. -/
structure ShortProductCert (D k B : ℕ) (S : Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  card_ge : 2 ≤ S.card
  progression : ∀ p ∈ S, ∃ d, d ∣ D ∧ p = d * k + 1
  product_mod : (∏ p ∈ S, (p : ZMod D)) = 1
  mod_four : ∀ p ∈ S, p % 4 = 3
  base_lt : ∀ p ∈ S, B < p
  signs : ∀ p ∈ S, ∀ q ∈ S, ∀ ℓ ∈ Nat.primesLE B,
    ∀ (hp : p.Prime) (hq : q.Prime),
      @legendreSym p ⟨hp⟩ (ℓ : ℤ) = @legendreSym q ⟨hq⟩ (ℓ : ℤ)

/-- A certified progression product is Carmichael and passes every positive
integer base through `B`. Coprimality supplies the common exponent, and
prime-base sign agreement extends to all the required bases. -/
theorem ShortProductCert.passes {D k B : ℕ} {S : Finset ℕ} (hcop : Nat.Coprime k D)
    (h : ShortProductCert D k B S) :
    let n := ∏ p ∈ S, p
    Nat.IsCarmichael n ∧ ∀ a : ℕ, 0 < a → a ≤ B → StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨hc, ho, hm⟩ := carmichael_primeProduct_of_progression D k hcop h.prime h.card_ge
    h.progression h.product_mod
  refine ⟨hc, fun a ha haB ↦ ?_⟩
  have hn (p : ℕ) (hp : p ∈ S) : ¬p ∣ a :=
    fun hd ↦ (haB.trans_lt (h.base_lt p hp)).not_ge (Nat.le_of_dvd ha hd)
  exact strongMillerRabinPass_all_of_signature_class {a} h.prime h.card_ge ho hm h.mod_four
    (fun _ hb ↦ (Finset.mem_singleton.mp hb).symm ▸ ha)
    (fun p hp _ hb ↦ (Finset.mem_singleton.mp hb).symm ▸ hn p hp)
    (fun p hp q hq b hb pp qp ↦ Finset.mem_singleton.mp hb ▸
      legendre_eq_of_prime_bases pp qp (fun ℓ hℓ ↦ h.signs p hp q hq ℓ hℓ pp qp) ha haB)
    a (Finset.mem_singleton_self a)

/-- Distinct finite sets of primes have distinct products. Prime divisibility
recovers membership, so families of certificates can be counted by their products. -/
theorem prime_finset_prod_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have hsub {A B : Finset ℕ} (ha : ∀ p ∈ A, p.Prime) (hb : ∀ p ∈ B, p.Prime)
      (hh : (∏ p ∈ A, p) = ∏ p ∈ B, p) : A ⊆ B := by
    intro p hp
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) hp
    rw [hh] at hd
    obtain ⟨q, hq, hdq⟩ := ((ha p hp).prime.dvd_finsetProd_iff id).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq (ha p hp) (hb q hq)).mp hdq).symm ▸ hq
  exact Finset.Subset.antisymm (hsub hS hT he) (hsub hT hS he.symm)

/-- A finite family of certified prime sets in an open interval yields exactly
as many distinct Carmichael products in that interval. Each product passes
all positive integer bases through the common cutoff. -/
theorem short_interval_products {D k B : ℕ} {X U : ℝ} (hcop : Nat.Coprime k D)
    (F : Finset (Finset ℕ)) (hcert : ∀ S ∈ F, ShortProductCert D k B S)
    (hwindow : ∀ S ∈ F, X < ((∏ p ∈ S, p : ℕ) : ℝ) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < U) :
    ∃ R : Finset ℕ, R.card = F.card ∧ ∀ n ∈ R, X < (n : ℝ) ∧ (n : ℝ) < U ∧
      Nat.IsCarmichael n ∧ ∀ a : ℕ, 0 < a → a ≤ B → StrongMillerRabinPass n (a : ZMod n) := by
  let prod (S : Finset ℕ) := ∏ p ∈ S, p
  refine ⟨F.image prod, Finset.card_image_of_injOn (fun S hS T hT h ↦
    prime_finset_prod_injective (hcert S hS).prime (hcert T hT).prime h), ?_⟩
  intro n hn
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  exact ⟨(hwindow S hS).1, (hwindow S hS).2, (hcert S hS).passes hcop⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
