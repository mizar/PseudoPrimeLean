/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.IntUnitsPower
public import PseudoPrime.PrimeTest.MillerRabin.AGP.SubgroupSubsetProduct

/-! # Independent products of Legendre signs on CRT coordinates -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Encode a parity bit as an integer unit, sending zero to the positive sign. -/
private def bitSign : ZMod 2 →+ Additive ℤˣ where
  toFun x := Additive.ofMul (if x = 0 then 1 else -1)
  map_zero' := rfl
  map_add' := by decide

/-- Both integer units occur as parity signs. -/
private theorem bitSign_surjective : Function.Surjective bitSign := by
  intro u
  rcases Int.units_eq_one_or u.toMul with h | h
  · exact ⟨0, Additive.toMul.injective h.symm⟩
  · exact ⟨1, Additive.toMul.injective h.symm⟩

/-- Multiply the signs on each specified set of prime coordinates. -/
def factorSignProducts {ι κ : Type*} (s : κ → Finset ι) : (ι → ℤˣ) →* (κ → ℤˣ) where
  toFun u j := ∏ i ∈ s j, u i
  map_one' := by
    funext j
    exact Finset.prod_const_one
  map_mul' u v := by
    funext j
    exact Finset.prod_mul_distrib

/-- Independent incidence rows over the two-element field realize every tuple of product signs. -/
theorem factorSignProducts_surjective {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    (s : κ → Finset ι)
    (h : LinearIndependent (ZMod 2) (fun j i => if i ∈ s j then 1 else 0 : κ → ι → ZMod 2)) :
    Function.Surjective (factorSignProducts s) := by
  classical
  let := Fintype.ofFinite ι
  let row (j : κ) (i : ι) : ZMod 2 := if i ∈ s j then 1 else 0
  have onto :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination (ZMod 2) (flip row)).mp
      ((span_flip_eq_top_iff_linearIndependent (f := row)).mpr h)
  intro u
  choose b hb using fun j => bitSign_surjective (Additive.ofMul (u j))
  obtain ⟨a, ha⟩ := onto b
  refine ⟨fun i => (bitSign (a i)).toMul, ?_⟩
  funext j
  change (∏ i ∈ s j, (bitSign (a i)).toMul) = u j
  have hj := congrFun ha j
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at hj
  change (∑ i, a i * row j i) = b j at hj
  simp only [row, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at hj
  have hs := congrArg (fun x => (bitSign x).toMul) hj
  simpa only [map_sum, toMul_sum, hb, toMul_ofMul] using hs

/-- For independent sets of odd seed primes, the common-signature subgroup has one
or two cosets of a kernel of index two to the number of independent products. -/
theorem card_factor_sign_preimage {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) {κ : Type*} [Fintype κ] (s : κ → Finset S)
    (h : LinearIndependent (ZMod 2) (fun j i => if i ∈ s j then 1 else 0 : κ → S → ZMod 2))
    (v : κ → ℤˣ) [Decidable (v = 1)] :
    Nat.card ((Subgroup.zpowers v).comap ((factorSignProducts s).comp (primeFactorSignMap S hS))) =
      (L.totient / 2 ^ Fintype.card κ) * (if v = 1 then 1 else 2) := by
  exact
    card_product_sign_preimage _
      ((factorSignProducts_surjective s h).comp (primeFactorSignMap_surjective S hS hodd)) v

/-- On a natural unit label, multiplying the local signs computes the Jacobi symbol
whose denominator is the product of the selected prime factors. -/
theorem factorSignProducts_label {L n : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hn : n.Coprime L) (T : Finset S) :
    ((∏ a ∈ T, primeFactorSignMap S hS (ZMod.unitOfCoprime n hn) a : ℤˣ) : ℤ) =
      jacobiSym (n : ℤ) (∏ a ∈ T, a.val) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, jacobiSym.one_right, Units.val_one]
  | insert a T ha
    ih =>
    have hnz (b : S) := (Nat.prime_of_mem_primeFactors (hS b.property)).ne_zero
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih, primeFactorSignMap_label,
      jacobiSym.mul_right' _ (hnz a) (Finset.prod_ne_zero_iff.mpr fun b _ => hnz b),
      jacobiSym.legendreSym.to_jacobiSym]

/-- Common signatures on square-class generators determine all odd seed-product coordinates
for candidate primes congruent to three modulo four. -/
theorem factorSignProducts_eq_of_signature {L p q : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    {κ : Type*} (s : κ → Finset S) (hodd : ∀ a ∈ S, a ≠ 2) (hp : p.Prime) (hq : q.Prime)
    (hpL : p.Coprime L) (hqL : q.Coprime L) (hp₄ : p % 4 = 3) (hq₄ : q % 4 = 3) {V W : Finset ℕ}
    (hVW : V ⊆ W) (hgen : GeneratesSquareClasses V W) (hpW : ∀ b ∈ W, ¬p ∣ b)
    (hqW : ∀ b ∈ W, ¬q ∣ b) (hw : ∀ i, (∏ a ∈ s i, a.val) ∈ W)
    (hsign : ∀ a ∈ V, @legendreSym p ⟨hp⟩ (a : ℤ) = @legendreSym q ⟨hq⟩ (a : ℤ)) :
    let χ := (factorSignProducts s).comp (primeFactorSignMap S hS)
    χ (ZMod.unitOfCoprime p hpL) = χ (ZMod.unitOfCoprime q hqL) := by
  intro χ
  funext i
  apply Units.ext
  change ((∏ a ∈ s i, primeFactorSignMap S hS _ a : ℤˣ) : ℤ) = _
  rw [factorSignProducts_label]
  change _ = ((∏ a ∈ s i, primeFactorSignMap S hS _ a : ℤˣ) : ℤ)
  rw [factorSignProducts_label]
  apply jacobi_eq_of_square_classes hp hq hp₄ hq₄ hVW hgen hpW hqW hsign (hw i)
  apply Nat.odd_iff.mp
  exact
    Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun a _ =>
      (Nat.prime_of_mem_primeFactors (hS a.property)).odd_of_ne_two (hodd a.val a.property)

/-- Extend parity vectors on the selected seed primes by zero at every other coordinate. -/
def extendSeedParity (S : Finset ℕ) : (S → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun x p := if h : p ∈ S then x ⟨p, h⟩ else 0
  map_add' x y := by
    funext p
    by_cases h : p ∈ S <;> simp only [h, dite_true, dite_false, Pi.add_apply, add_zero]
  map_smul' r x := by
    funext p
    by_cases h : p ∈ S <;>
      simp only [h, dite_true, dite_false, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- Seed-supported parity vectors whose zero extension lies in the square-class span of W. -/
def seedClassIntersection (W S : Finset ℕ) : Submodule (ZMod 2) (S → ZMod 2) :=
  (Submodule.span (ZMod 2) (Set.range fun b : W => squareClassVector b.val)).comap
    (extendSeedParity S)

/-- When each base has even valuation outside S, restriction to S preserves the full
square-class rank. Extension by zero identifies the intersection with the base span. -/
theorem seed_rank_eq_of_supported (W S : Finset ℕ)
    (hs : ∀ b ∈ W, ∀ p ∉ S, squareClassVector b p = 0) :
    Module.finrank (ZMod 2) (seedClassIntersection W S) = squareClassRank W := by
  have hi : Function.Injective (extendSeedParity S) := by
    intro x y h
    funext p
    simpa only [extendSeedParity, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left p.property] using
      congrFun h p.val
  have hr :
    Submodule.span (ZMod 2) (Set.range fun b : W => squareClassVector b.val) ≤
      (extendSeedParity S).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    refine ⟨fun p => squareClassVector b.val p.val, ?_⟩
    funext p
    change (if h : p ∈ S then squareClassVector b.val (⟨p, h⟩ : S).val else 0) = _
    by_cases h : p ∈ S
    · rw [dite_eq_left h]
    · exact (dite_eq_right h).trans (hs b.val b.property p h).symm
  have he :=
    (Submodule.equivMapOfInjective (extendSeedParity S) hi (seedClassIntersection W S)).finrank_eq
  exact
    he.trans
      (congrArg (fun U : Submodule (ZMod 2) (ℕ → ZMod 2) => Module.finrank (ZMod 2) U)
        (Submodule.map_comap_eq_self hr))

/-- Supports of a basis of the seed-supported square classes, indexed by the intersection rank. -/
noncomputable def seedBasisSupports (W S : Finset ℕ) :
    Fin (Module.finrank (ZMod 2) (seedClassIntersection W S)) → Finset S := fun j =>
  Finset.univ.filter fun p => (Module.finBasis (ZMod 2) (seedClassIntersection W S) j).val p ≠ 0

private theorem seedBasis_indicator (W S : Finset ℕ)
    (j : Fin (Module.finrank (ZMod 2) (seedClassIntersection W S))) :
    (fun p => if p ∈ seedBasisSupports W S j then 1 else 0 : S → ZMod 2) =
      (Module.finBasis (ZMod 2) (seedClassIntersection W S) j).val := by
  funext p
  simp only [seedBasisSupports, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (show ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x by decide) _

/-- The common-signature subgroup has index determined by the full intersection rank
and by whether the chosen signature is trivial. -/
theorem card_seed_basis_preimage {L : ℕ} [NeZero L] (W S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : Fin (Module.finrank (ZMod 2) (seedClassIntersection W S)) → ℤˣ)
    [Decidable (v = 1)] :
    Nat.card
        ((Subgroup.zpowers v).comap
          ((factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS))) =
      (L.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W S)) *
        (if v = 1 then 1 else 2) := by
  have hi :=
    (Module.finBasis (ZMod 2) (seedClassIntersection W S)).linearIndependent.map'
      (seedClassIntersection W S).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he := funext (seedBasis_indicator W S)
  have hind :
    LinearIndependent (ZMod 2)
      (fun j p => if p ∈ seedBasisSupports W S j then 1 else 0 :
        Fin (Module.finrank (ZMod 2) (seedClassIntersection W S)) → S → ZMod 2) :=
    he.symm ▸ hi
  simpa only [Fintype.card_fin] using
    card_factor_sign_preimage S hS hodd (seedBasisSupports W S) hind v

/-- The parity vector of a squarefree seed product is the zero-extended indicator of its factors. -/
theorem seedProduct_vector {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (T : Finset S) :
    squareClassVector (∏ a ∈ T, a.val) = extendSeedParity S (fun a => if a ∈ T then 1 else 0) := by
  funext p
  change (((∏ a ∈ T, a.val).factorization p : ℕ) : ZMod 2) = _
  rw [Nat.factorization_prod_apply (g := Subtype.val) (fun a _ => (hp a.val a.property).ne_zero)]
  have hf (a : S) := (hp a.val a.property).factorization
  simp only [hf, Finsupp.single_apply, extendSeedParity, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : p ∈ S
  · let b : S := ⟨p, h⟩
    have he (a : S) : a.val = p ↔ a = b := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp only [he, Finset.sum_ite_eq', Nat.cast_ite, Nat.cast_one, Nat.cast_zero, h, dite_true]
    rfl
  · have he (a : S) : a.val ≠ p := fun e => h (e ▸ a.property)
    simp only [he, ite_false, Finset.sum_const_zero, Nat.cast_zero, h, dite_false]

/-- Each selected basis product represents a square class generated by the original bases. -/
theorem seedBasisProduct_mem_span (W S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (j : Fin (Module.finrank (ZMod 2) (seedClassIntersection W S))) :
    squareClassVector (∏ a ∈ seedBasisSupports W S j, a.val) ∈
      Submodule.span (ZMod 2) (Set.range fun b : W => squareClassVector b.val) := by
  rw [seedProduct_vector hp, seedBasis_indicator]
  exact (Module.finBasis (ZMod 2) (seedClassIntersection W S) j).property

/-- Primes three modulo four agreeing on W have identical CRT labels on the automatically
selected intersection basis. Coprimality with the seed excludes every basis-product factor. -/
theorem seedBasis_eq_of_signature {L p q : ℕ} (W S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ a ∈ S, a ≠ 2) (hp : p.Prime) (hq : q.Prime) (hpL : p.Coprime L) (hqL : q.Coprime L)
    (hp₄ : p % 4 = 3) (hq₄ : q % 4 = 3) (hpW : ∀ b ∈ W, ¬p ∣ b) (hqW : ∀ b ∈ W, ¬q ∣ b)
    (hsign : ∀ a ∈ W, @legendreSym p ⟨hp⟩ (a : ℤ) = @legendreSym q ⟨hq⟩ (a : ℤ)) :
    let χ := (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS)
    χ (ZMod.unitOfCoprime p hpL) = χ (ZMod.unitOfCoprime q hqL) := by
  intro χ
  funext j
  apply Units.ext
  let T := seedBasisSupports W S j
  have avoid {r : ℕ} (hr : r.Prime) (hrL : r.Coprime L) : ¬r ∣ ∏ a ∈ T, a.val := by
    intro hd
    obtain ⟨a, _, ha⟩ := (hr.prime.dvd_finsetProd_iff Subtype.val).mp hd
    exact hr.coprime_iff_not_dvd.mp hrL (ha.trans (Nat.mem_primeFactors.mp (hS a.property)).2.1)
  have prime (a : ℕ) (ha : a ∈ S) := Nat.prime_of_mem_primeFactors (hS ha)
  have ho : Odd (∏ a ∈ T, a.val) :=
    Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun a _ =>
      (prime a.val a.property).odd_of_ne_two (hodd a.val a.property)
  change
    ((∏ a ∈ T, primeFactorSignMap S hS _ a : ℤˣ) : ℤ) =
      ((∏ a ∈ T, primeFactorSignMap S hS _ a : ℤˣ) : ℤ)
  rw [factorSignProducts_label, factorSignProducts_label]
  exact
    jacobi_eq_of_mem_span hp hq hp₄ hq₄ hpW hqW (avoid hp hpL) (avoid hq hqL) (Nat.odd_iff.mp ho)
      hsign (seedBasisProduct_mem_span W S prime j)

/-- A common signature on W supplies a passing Carmichael product using all independent
seed-supported square classes. Their intersection rank determines the subgroup order
in the subset-size bound; the reference prime determines its one- or two-coset factor. -/
theorem carmichael_subset_of_seed_basis {L : ℕ} [NeZero L] (W P S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ r ∈ S, r ≠ 2) {p₀ : ℕ} (hp₀ : p₀ ∈ P) (k : ℕ)
    (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hprime : ∀ p ∈ P, p.Prime) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    let χ := (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS)
    let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ hp₀))
    let H := (Subgroup.zpowers v).comap χ
    let order :=
      (L.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W S)) *
        (if v = 1 then 1 else 2)
    let cap := subgroupProductCap (Monoid.exponent H) order
    cap ≤ (P.erase (k * L + 1)).card →
      ∃ U : Finset ℕ,
        U ⊆ P.erase (k * L + 1) ∧
          2 ≤ U.card ∧
          U.card ≤ cap ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  let χ := (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS)
  let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ hp₀))
  let H := (Subgroup.zpowers v).comap χ
  have hc := card_seed_basis_preimage W S hS hodd v
  change Nat.card H = _ at hc
  dsimp only
  rw [← hc]
  apply
    carmichael_subset_of_subgroup H Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card) Monoid.pow_exponent_eq_one le_rfl W P
      k hkL hcop _ hform hprime hmod hW havoid hsign
  intro p hp h
  change χ (ZMod.unitOfCoprime p h) ∈ Subgroup.zpowers v
  have he :=
    seedBasis_eq_of_signature W S hS hodd (hprime p hp) (hprime p₀ hp₀) h (hcop p₀ hp₀) (hmod p hp)
      (hmod p₀ hp₀) (havoid p hp) (havoid p₀ hp₀)
      (fun a ha => hsign p hp p₀ hp₀ a ha (hprime p hp) (hprime p₀ hp₀))
  change χ (ZMod.unitOfCoprime p h) = v at he
  rw [he]
  exact Subgroup.mem_zpowers v

/-- The subgroup attached to any realized seed-basis pattern has cap at most
the uniform CRT cap at the rank of the seed-supported square classes. -/
theorem seed_basis_cap_le {L : ℕ} [NeZero L] (W S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : Fin (Module.finrank (ZMod 2) (seedClassIntersection W S)) → ℤˣ) :
    let χ := (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS)
    let H := (Subgroup.zpowers v).comap χ
    subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤
      crtSignatureCap L (Module.finrank (ZMod 2) (seedClassIntersection W S)) := by
  classical
  intro χ H
  have hk :
    Nat.card H ≤ 2 * (L.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W S)) := by
    change Nat.card ((Subgroup.zpowers v).comap _) ≤ _
    rw [card_seed_basis_preimage W S hS hodd v, Nat.mul_comm]
    apply Nat.mul_le_mul_right
    split_ifs <;> decide
  exact subgroup_cap_le_crt H hk

/-- Choose a realized signature class after discarding the exceptional prime.
The CRT cap counts independent seed-supported square classes, including products
of seed primes whose individual classes need not belong to the span of W. -/
theorem carmichael_subset_of_seed_supply {L : ℕ} [NeZero L] (W P S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ p ∈ S, p ≠ 2) (k : ℕ) (hkL : k.Coprime L)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hprime : ∀ p ∈ P, p.Prime) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let Q := P.erase (k * L + 1)
    let K := crtSignatureCap L (Module.finrank (ZMod 2) (seedClassIntersection W S))
    legendreSignatureCount W Q * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  classical
  intro Q K hsize
  have hQP : Q ⊆ P := Finset.erase_subset _ _
  obtain ⟨V, hv, hp, hcard, hsign⟩ :=
    exists_large_realized_signature_class W (K - 1) (fun p h ↦ hprime p (hQP h))
      (fun p h ↦ havoid p (hQP h)) hsize
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcard)
  have hVP := hv.trans hQP
  have hc :=
    carmichael_subset_of_seed_basis W V S hS hodd hp₀ k hkL (fun p h ↦ hcop p (hVP h))
      (fun p h ↦ hform p (hVP h)) hp (fun p h ↦ hmod p (hVP h)) hW (fun p h ↦ havoid p (hVP h))
      hsign
  have he : V.erase (k * L + 1) = V :=
    Finset.erase_eq_of_notMem (fun h ↦ Finset.notMem_erase _ _ (hv h))
  dsimp only at hc
  rw [he] at hc
  let χ := (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS)
  let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ (hVP hp₀)))
  have hcap := seed_basis_cap_le W S hS hodd v
  dsimp only at hcap
  rw [card_seed_basis_preimage W S hS hodd v] at hcap
  have hk : K ≤ V.card := (Nat.sub_le_iff_le_add.mp (le_refl (K - 1))).trans hcard
  obtain ⟨U, hu, hu₂, huK, hn, hpass⟩ := hc (hcap.trans hk)
  exact ⟨U, hu.trans hv, hu₂, huK.trans hcap, hn, hpass⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
