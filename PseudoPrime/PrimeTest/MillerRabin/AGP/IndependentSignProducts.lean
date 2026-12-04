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

/-- A coordinate of the product-sign map multiplies the local signs on its support. -/
theorem factorSignProducts_apply {ι κ : Type*} (s : κ → Finset ι) (u : ι → ℤˣ) (j : κ) :
    factorSignProducts s u j = ∏ i ∈ s j, u i := by rfl

/-- A product of sign rows recovers the unique coordinate that occurs with odd
multiplicity. The parity certificate allows that coordinate to be absent as a singleton row. -/
theorem factorSignProducts_recover {ι κ : Type*} [Finite ι] [DecidableEq ι] (s : κ → Finset ι)
    (J : Finset κ) (p : ι) (z : ι → ℤˣ)
    (h : ∀ q, (J.filter (fun j ↦ q ∈ s j)).card % 2 = if q = p then 1 else 0) :
    (∏ j ∈ J, factorSignProducts s z j) = z p := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hs (q : ι) : z q ^ 2 = 1 := by
    rcases Int.units_eq_one_or (z q) with hq | hq
    · rw [hq, one_pow]
    · rw [hq]
      decide
  calc
    _ = ∏ j ∈ J, ∏ q ∈ s j, z q := Finset.prod_congr rfl (fun j _ ↦ factorSignProducts_apply s z j)
    _ = ∏ q : ι, ∏ j ∈ J.filter (fun j ↦ q ∈ s j), z q :=
      Finset.prod_comm'
        (by
          intro j q
          simp only [Finset.mem_filter, Finset.mem_univ, and_true])
    _ = ∏ q : ι, (if q = p then z p else 1) := by
      apply Finset.prod_congr rfl
      intro q _
      rw [Finset.prod_const]
      set n := (J.filter (fun j ↦ q ∈ s j)).card
      have hn : n % 2 = if q = p then 1 else 0 := h q
      conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, hs q, one_pow, mul_one, hn]
      by_cases hqp : q = p
      · rw [ite_eq_left hqp, ite_eq_left hqp, pow_one, hqp]
      · rw [ite_eq_right hqp, ite_eq_right hqp, pow_zero]
    _ = z p := by rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ p)]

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

/-- Extending the parity vector of a selected prime by zero gives its
ambient square-class vector. Thus single-prime membership depends only on the bases. -/
theorem seed_single_mem_iff (W S : Finset ℕ) (p : S) (hp : p.val.Prime) :
    Pi.single p (1 : ZMod 2) ∈ seedClassIntersection W S ↔
      squareClassVector p.val ∈
        Submodule.span (ZMod 2) (Set.range fun b : W ↦ squareClassVector b.val) := by
  have h : extendSeedParity S (Pi.single p 1) = squareClassVector p.val := by
    funext q
    rw [squareClassVector, hp.factorization, Finsupp.single_apply]
    by_cases hq : q ∈ S
    · rw [show extendSeedParity S (Pi.single p 1) q = (Pi.single p 1 : S → ZMod 2) ⟨q, hq⟩ by
          simp only [extendSeedParity, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hq]]
      by_cases he : q = p.val
      · have he' : (⟨q, hq⟩ : S) = p := Subtype.ext he
        rw [he', Pi.single_eq_same, ite_eq_left he.symm, Nat.cast_one]
      · have he' : (⟨q, hq⟩ : S) ≠ p := fun hx ↦ he (congrArg Subtype.val hx)
        rw [Pi.single_eq_of_ne he', ite_eq_right (Ne.symm he), Nat.cast_zero]
    · have he : q ≠ p.val := fun he ↦ hq (he.symm ▸ p.property)
      simp only [extendSeedParity, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hq,
        ite_eq_right (Ne.symm he), Nat.cast_zero]
  rw [seedClassIntersection, Submodule.mem_comap, h]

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

/-- A coordinate vector in the seed intersection has a parity certificate from
the support of its basis representation over the two-element field. -/
theorem seedBasis_recover_of_mem (W S : Finset ℕ) (p : S)
    (hp : Pi.single p (1 : ZMod 2) ∈ seedClassIntersection W S) :
    ∃ J : Finset (Fin (Module.finrank (ZMod 2) (seedClassIntersection W S))),
      ∀ q, (J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card % 2 = if q = p then 1 else 0 := by
  classical
  let U := seedClassIntersection W S
  let b := Module.finBasis (ZMod 2) U
  let c := b.repr ⟨Pi.single p 1, hp⟩
  let J := Finset.univ.filter (fun i ↦ c i ≠ 0)
  refine ⟨J, ?_⟩
  intro q
  have he : (∑ i, c i * (b i).val q) = (Pi.single p (1 : ZMod 2) : S → ZMod 2) q := by
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] using congrArg (fun z : U ↦ z.val q) (b.sum_repr ⟨Pi.single p 1, hp⟩)
  have hsum :
    (∑ i, c i * (b i).val q) =
      ((J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card : ZMod 2) := by
    rw [show
        ((J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card : ZMod 2) =
          ∑ i ∈ J.filter (fun i ↦ q ∈ seedBasisSupports W S i), (1 : ZMod 2)
        by rw [Finset.sum_const, nsmul_one],
      Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [← congrFun (seedBasis_indicator W S i) q]
    by_cases hi : c i = 0
    · rw [ite_eq_right (not_not_intro hi), hi, zero_mul]
    · have hc : c i = 1 := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c i) |>.resolve_left hi
      rw [ite_eq_left hi, hc, one_mul]
  have hv := congrArg ZMod.val (hsum.symm.trans he)
  rw [ZMod.val_natCast] at hv
  by_cases hqp : q = p
  · subst q
    simpa only [Pi.single_eq_same, ZMod.val_one, ite_true] using hv
  · simpa only [Pi.single_eq_of_ne hqp, ZMod.val_zero, ite_eq_right hqp] using hv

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

/-- Evaluate the independent base square classes supported on the odd prime factors
of the reduced modulus. This map gives the signature used for the class subgroup. -/
@[expose]
noncomputable def classSeedSignMap (W : Finset ℕ) (A : ℕ) :
    (ZMod A)ˣ →*
      (Fin (Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2))) → ℤˣ) :=
  let S := A.primeFactors.erase 2
  (factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S (Finset.erase_subset _ _))

/-- The modular units whose seed signs lie in the cyclic subgroup spanned
by the class representative's sign vector. -/
noncomputable def classSignSubgroup (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ) : Subgroup (ZMod A)ˣ :=
  (Subgroup.zpowers (classSeedSignMap W A u)).comap (classSeedSignMap W A)

/-- The order of the subgroup for the realized seed signs.
The kernel has index two to the intersection rank, with one or two cosets
according to whether the representative's sign vector is trivial. -/
theorem card_classSignSubgroup (W : Finset ℕ) (A : ℕ) [NeZero A] (u : (ZMod A)ˣ) :
    Nat.card (classSignSubgroup W A u) =
      (A.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2))) *
        (if classSeedSignMap W A u = 1 then 1 else 2) :=
  card_seed_basis_preimage W (A.primeFactors.erase 2) (Finset.erase_subset _ _)
    (fun _ hp ↦ (Finset.mem_erase.mp hp).1) (classSeedSignMap W A u)

/-- Compute the cap from the actual subgroup exponent and order at the smallest
surviving candidate. The empty class has positive cap and cannot be selected. -/
noncomputable def classSignProductCap (W : Finset ℕ) (A : ℕ) (P : Finset ℕ) : ℕ :=
  if h : P.Nonempty then
    let p := P.min' h
    if hp : p.Coprime A then
      let H := classSignSubgroup W A (ZMod.unitOfCoprime p hp)
      max 1 (subgroupProductCap (Monoid.exponent H) (Nat.card H))
    else 1
  else 1

/-- At a nonempty class with a coprime minimum, evaluate the cap in the
subgroup determined by that minimum's signs. -/
theorem classSignProductCap_eq (W : Finset ℕ) (A : ℕ) (P : Finset ℕ) (hP : P.Nonempty)
    (hp : (P.min' hP).Coprime A) :
    let H := classSignSubgroup W A (ZMod.unitOfCoprime (P.min' hP) hp)
    classSignProductCap W A P = max 1 (subgroupProductCap (Monoid.exponent H) (Nat.card H)) := by
  intro H
  rw [classSignProductCap, dite_eq_left hP, dite_eq_left hp]

/-- At a nonempty class with a coprime minimum, the exact subgroup threshold
is bounded by the class cap. -/
theorem subgroupProductCap_le_classSign (W : Finset ℕ) (A : ℕ) (P : Finset ℕ) (hP : P.Nonempty)
    (hp : (P.min' hP).Coprime A) :
    let H := classSignSubgroup W A (ZMod.unitOfCoprime (P.min' hP) hp)
    subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤ classSignProductCap W A P := by
  intro H
  rw [classSignProductCap, dite_eq_left hP, dite_eq_left hp]
  exact le_max_right _ _

/-- Units with the representative's seed signs belong to its class subgroup. -/
theorem mem_classSignSubgroup_of_eq {W : Finset ℕ} {A : ℕ} {u x : (ZMod A)ˣ}
    (h : classSeedSignMap W A x = classSeedSignMap W A u) : x ∈ classSignSubgroup W A u := by
  change classSeedSignMap W A x ∈ Subgroup.zpowers (classSeedSignMap W A u)
  rw [h]
  exact Subgroup.mem_zpowers _

/-- Every class cap is positive, including the fallback cap for an empty class. -/
theorem classSignProductCap_pos (W : Finset ℕ) (A : ℕ) (P : Finset ℕ) :
    0 < classSignProductCap W A P := by
  by_cases h : P.Nonempty
  · rw [classSignProductCap, dite_eq_left h]
    dsimp only
    split
    · exact zero_lt_one.trans_le (le_max_left _ _)
    · exact zero_lt_one
  · rw [classSignProductCap, dite_eq_right h]
    exact zero_lt_one

/-- The realized subgroup cap is no larger than the uniform CRT cap with the
same positive floor and the same odd factors of the nonzero modulus. -/
theorem classSignProductCap_le (W : Finset ℕ) (A : ℕ) [NeZero A] (P : Finset ℕ) :
    classSignProductCap W A P ≤
      max 1
        (crtSignatureCap A
          (Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2)))) := by
  classical
  by_cases h : P.Nonempty
  · rw [classSignProductCap, dite_eq_left h]
    dsimp only
    split
    · rename_i hp
      apply max_le_max_left
      let S := A.primeFactors.erase 2
      have hS : S ⊆ A.primeFactors := Finset.erase_subset _ _
      exact
        seed_basis_cap_le W S hS (fun _ hr ↦ (Finset.mem_erase.mp hr).1)
          (((factorSignProducts (seedBasisSupports W S)).comp (primeFactorSignMap S hS))
            (ZMod.unitOfCoprime (P.min' h) hp))
    · exact le_max_left _ _
  · rw [classSignProductCap, dite_eq_right h]
    exact le_max_left _ _

/-- Bound the realized cap using any certified exponent bound for the representative's
subgroup and its explicit one- or two-coset order. The ambient order is an independent
upper bound for the subgroup exponent. -/
theorem classSignProductCap_le_certified (W : Finset ℕ) (A : ℕ) [NeZero A] (P : Finset ℕ)
    (hP : P.Nonempty) (hp : (P.min' hP).Coprime A) (m : ℕ) :
    let u := ZMod.unitOfCoprime (P.min' hP) hp
    let H := classSignSubgroup W A u
    let N :=
      (A.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2))) *
        (if classSeedSignMap W A u = 1 then 1 else 2)
    (∀ x : H, x ^ m = 1) →
      0 < m → classSignProductCap W A P ≤ max 1 (subgroupProductCap (min m N) N) := by
  intro u H N hm hmpos
  have hN : Nat.card H = N := card_classSignSubgroup W A u
  have he : Monoid.exponent H ≤ m :=
    Nat.le_of_dvd hmpos (Monoid.exponent_dvd_of_forall_pow_eq_one hm)
  have hcard : Monoid.exponent H ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card
  have heN : Monoid.exponent H ≤ min m N := le_min he (hN ▸ hcard)
  have hcap :=
    subgroupProductCap_mono Monoid.ExponentExists.of_finite.exponent_pos heN hN.le hcard
      (min_le_right m N)
  rw [classSignProductCap, dite_eq_left hP, dite_eq_left hp]
  exact max_le_max_left 1 hcap

/-- A certificate using only the ambient Carmichael exponent and the order
of the realized class subgroup. No exponent computation in the subgroup is needed. -/
theorem classSignProductCap_le_carmichael (W : Finset ℕ) (A : ℕ) [NeZero A] (P : Finset ℕ)
    (hP : P.Nonempty) (hp : (P.min' hP).Coprime A) :
    let u := ZMod.unitOfCoprime (P.min' hP) hp
    let N :=
      (A.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2))) *
        (if classSeedSignMap W A u = 1 then 1 else 2)
    classSignProductCap W A P ≤
      max 1 (subgroupProductCap (min (ArithmeticFunction.carmichael A) N) N) := by
  intro u N
  apply classSignProductCap_le_certified W A P hP hp
  · intro x
    rw [ArithmeticFunction.carmichael_eq_exponent']
    exact Subtype.ext (Monoid.pow_exponent_eq_one (x : (ZMod A)ˣ))
  · rw [ArithmeticFunction.carmichael_eq_exponent']
    exact Monoid.ExponentExists.of_finite.exponent_pos

/-- If an independent seed sign has singleton support and is positive on the
representative, every member of the class subgroup has positive sign at that prime. -/
theorem classSign_singleton_eq_one (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (x : classSignSubgroup W A u) :
    let S := A.primeFactors.erase 2
    ∀ (p : S) (i : Fin (Module.finrank (ZMod 2) (seedClassIntersection W S))),
      seedBasisSupports W S i = {p} →
        classSeedSignMap W A u i = 1 →
        primeFactorSignMap S (Finset.erase_subset _ _) x.val p = 1 := by
  intro S p i hi hu
  obtain ⟨k, hk⟩ := x.property
  have hpos : classSeedSignMap W A x.val i = 1 := by
    have h := congrFun hk i
    change classSeedSignMap W A u i ^ k = classSeedSignMap W A x.val i at h
    rw [hu, one_zpow] at h
    exact h.symm
  rw [classSeedSignMap, MonoidHom.comp_apply, factorSignProducts_apply, hi,
    Finset.prod_singleton] at hpos
  exact hpos

/-- A parity certificate and a positive product of representative signs force
the recovered prime coordinate to be positive throughout the class subgroup. -/
theorem classSign_recovered_eq_one (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (x : classSignSubgroup W A u) :
    let S := A.primeFactors.erase 2
    ∀ (p : S) (J : Finset (Fin (Module.finrank (ZMod 2) (seedClassIntersection W S)))),
      (∀ q, (J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card % 2 = if q = p then 1 else 0) →
        (∏ i ∈ J, classSeedSignMap W A u i) = 1 →
        primeFactorSignMap S (Finset.erase_subset _ _) x.val p = 1 := by
  intro S p J hj hu
  obtain ⟨k, hk⟩ := x.property
  have hpos : (∏ i ∈ J, classSeedSignMap W A x.val i) = 1 := by
    calc
      _ = ∏ i ∈ J, classSeedSignMap W A u i ^ k :=
        Finset.prod_congr rfl (fun i _ ↦ (congrFun hk i).symm)
      _ = _ := by rw [Finset.prod_zpow, hu, one_zpow]
  rw [classSeedSignMap, MonoidHom.comp_apply] at hpos
  rwa [factorSignProducts_recover _ J p _ hj] at hpos

/-- For a squarefree modulus, local orders at recovered positive
coordinates may be halved before taking the CRT lcm. Other factors retain their
full unit group orders. -/
theorem classSign_pow_lcm (W : Finset ℕ) (A : ℕ) [NeZero A] (hsq : Squarefree A) (u : (ZMod A)ˣ)
    (F : Finset ℕ) :
    let S := A.primeFactors.erase 2
    (∀ p ∈ F,
        ∃ (hp : p ∈ S),
          ∃ J,
            (∀ q,
                (J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card % 2 =
                  if q = ⟨p, hp⟩ then 1 else 0) ∧
              (∏ i ∈ J, classSeedSignMap W A u i) = 1) →
      ∀ x : classSignSubgroup W A u,
        x ^ A.primeFactors.lcm (fun p ↦ if p ∈ F then p / 2 else p - 1) = 1 := by
  intro S hF x
  apply Subtype.ext
  apply unit_pow_lcm_of_local hsq x.val
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  let _ : NeZero p.val := ⟨hp.ne_zero⟩
  by_cases h : p.val ∈ F
  · obtain ⟨hpS, i, hi, hu⟩ := hF p h
    rw [ite_eq_left h]
    apply primeLegendre_half_pow hp (Finset.mem_erase.mp hpS).1
    have hs := classSign_recovered_eq_one W A u x ⟨p, hpS⟩ i hi hu
    rw [primeFactorSignMap_apply] at hs
    rw [primeFactorUnitsMap_apply]
    exact hs
  rw [ite_eq_right h, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

/-- A local unit with the same quadratic sign as a class member's coordinate
lifts to the class subgroup. Replace just that coordinate using CRT. -/
theorem classSign_lift_local (W : Finset ℕ) (A : ℕ) [NeZero A] (u : (ZMod A)ˣ) (p : A.primeFactors)
    (x : classSignSubgroup W A u) (w : (ZMod p.val)ˣ)
    (hs :
      primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors p.property) w =
        primeFactorSignMap A.primeFactors (fun _ h ↦ h) x.val p) :
    ∃ y : classSignSubgroup W A u,
      primeFactorUnitsMap A.primeFactors (fun _ h ↦ h) y.val p = w := by
  classical
  let localUnits := primeFactorUnitsMap A.primeFactors (fun _ h ↦ h)
  let f := Function.update (localUnits x.val) p w
  obtain ⟨y, hy⟩ := primeFactorUnitsMap_surjective A.primeFactors (fun _ h ↦ h) f
  have hsign :
    primeFactorSignMap A.primeFactors (fun _ h ↦ h) y =
      primeFactorSignMap A.primeFactors (fun _ h ↦ h) x.val := by
    funext q
    rw [primeFactorSignMap_apply, ← primeFactorUnitsMap_apply A.primeFactors (fun _ h ↦ h) y q, hy]
    by_cases hqp : q = p
    · subst q
      rw [show f p = w from Function.update_self ..]
      exact hs
    · rw [show f q = localUnits x.val q from Function.update_of_ne hqp ..]
      rw [primeFactorSignMap_apply]
      exact congrArg _ (primeFactorUnitsMap_apply A.primeFactors (fun _ h ↦ h) x.val q)
  have hySign : classSeedSignMap W A y = classSeedSignMap W A x.val := by
    have hrest (z : (ZMod A)ˣ) (q : A.primeFactors.erase 2) :
      primeFactorSignMap (A.primeFactors.erase 2) (Finset.erase_subset _ _) z q =
        primeFactorSignMap A.primeFactors (fun _ h ↦ h) z
          ⟨q.val, Finset.mem_of_mem_erase q.property⟩ := by
      rw [primeFactorSignMap_apply, primeFactorSignMap_apply]
    rw [classSeedSignMap, MonoidHom.comp_apply, MonoidHom.comp_apply]
    exact
      congrArg _ (funext fun q ↦ (hrest y q).trans ((congrFun hsign _).trans (hrest x.val q).symm))
  have hyH : y ∈ classSignSubgroup W A u := by
    change classSeedSignMap W A y ∈ Subgroup.zpowers (classSeedSignMap W A u)
    rw [hySign]
    exact x.property
  exact ⟨⟨y, hyH⟩, (congrFun hy p).trans (Function.update_self ..)⟩

/-- The local Legendre kernel always lifts to the class subgroup, and a negative
sign at the same factor makes the projection onto the local unit group surjective. -/
theorem classSign_local_lift_of_sign (W : Finset ℕ) (A : ℕ) [NeZero A] (u : (ZMod A)ˣ)
    (p : A.primeFactors) (w : (ZMod p.val)ˣ)
    (h :
      primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors p.property) w = 1 ∨
        ∃ x : classSignSubgroup W A u,
          primeFactorSignMap A.primeFactors (fun _ h ↦ h) x.val p = -1) :
    ∃ y : classSignSubgroup W A u,
      primeFactorUnitsMap A.primeFactors (fun _ h ↦ h) y.val p = w := by
  have hone (hw : primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors p.property) w = 1) :=
    classSign_lift_local W A u p 1 w
      (by
        rw [OneMemClass.coe_one, map_one]; exact hw)
  rcases h with hw | ⟨x, hx⟩
  · exact hone hw
  rcases
    Int.units_eq_one_or (primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors p.property) w) with
    hw | hw
  · exact hone hw
  exact classSign_lift_local W A u p x w (hw.trans hx.symm)

/-- The powers of a sign vector are exactly the trivial vector and itself. -/
private theorem mem_sign_zpowers {ι : Type*} {v z : ι → ℤˣ} :
    z ∈ Subgroup.zpowers v ↔ z = 1 ∨ z = v := by
  constructor
  · rintro ⟨n, rfl⟩
    have hv : v ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      funext i
      rcases Int.units_eq_one_or (v i) with hi | hi
      · change v i ^ 2 = 1
        rw [hi, one_pow]
      · change v i ^ 2 = 1
        rw [hi]
        decide
    have hn : v ^ n = v ^ (n % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul, hv, one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · exact Or.inl (show v ^ n = 1 by rw [hn, h, zpow_zero])
    · exact Or.inr (show v ^ n = v by rw [hn, h, zpow_one])
  intro h
  rcases h with h | h
  · rw [h]
    exact (Subgroup.zpowers v).one_mem
  · rw [h]
    exact Subgroup.mem_zpowers v

/-- Check a local sign using only tuples of odd-factor signs. A tuple is
admissible if its basis products are trivial or equal the representative's products. -/
@[expose]
def classSignFixed (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ) (p : A.primeFactors.erase 2) : Prop :=
  let S := A.primeFactors.erase 2
  ∀ z : S → ℤˣ,
    factorSignProducts (seedBasisSupports W S) z = 1 ∨
        factorSignProducts (seedBasisSupports W S) z = classSeedSignMap W A u →
      z p = 1

/-- A prime coordinate in the seed intersection is fixed when its local sign on the
representative is positive. Extract an incidence certificate from its basis expansion. -/
theorem classSignFixed_of_basis_mem (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (p : A.primeFactors.erase 2)
    (hp : Pi.single p (1 : ZMod 2) ∈ seedClassIntersection W (A.primeFactors.erase 2))
    (hu : primeFactorSignMap (A.primeFactors.erase 2) (Finset.erase_subset _ _) u p = 1) :
    classSignFixed W A u p := by
  let S := A.primeFactors.erase 2
  obtain ⟨J, hJ⟩ := seedBasis_recover_of_mem W S p hp
  intro z hz
  have hz' := factorSignProducts_recover (seedBasisSupports W S) J p z hJ
  rcases hz with h | h
  · rw [h] at hz'
    simp only [Pi.one_apply, Finset.prod_const_one] at hz'
    exact hz'.symm
  · rw [h, classSeedSignMap, MonoidHom.comp_apply] at hz'
    exact hz'.symm.trans ((factorSignProducts_recover (seedBasisSupports W S) J p _ hJ).trans hu)

/-- A fixed prime coordinate belongs to the intersection of square-class spans.
A separating linear functional would otherwise give a negative coordinate in a
sign tuple with all basis products positive. -/
theorem basis_mem_of_classSignFixed (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (p : A.primeFactors.erase 2) (hp : classSignFixed W A u p) :
    Pi.single p (1 : ZMod 2) ∈ seedClassIntersection W (A.primeFactors.erase 2) := by
  classical
  let S := A.primeFactors.erase 2
  let U := seedClassIntersection W S
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).mp
  intro φ hφ
  let z : S → ℤˣ := fun q ↦ (bitSign (φ (Pi.single q 1))).toMul
  have htuple : factorSignProducts (seedBasisSupports W S) z = 1 := by
    funext i
    let b := (Module.finBasis (ZMod 2) U i).val
    have hb : (∑ q ∈ seedBasisSupports W S i, (Pi.single q (1 : ZMod 2) : S → ZMod 2)) = b := by
      calc
        _ =
            ∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ seedBasisSupports W S i),
              (Pi.single q (1 : ZMod 2) : S → ZMod 2) :=
          by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = b := ?_
      rw [← LinearMap.sum_single_apply (fun _ : S ↦ ZMod 2) b, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      have hbq : (if q ∈ seedBasisSupports W S i then 1 else 0 : ZMod 2) = b q :=
        congrFun (seedBasis_indicator W S i) q
      rw [← hbq]
      split
      · rfl
      · rw [Pi.single_zero]
    have hzero : φ b = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ b (Module.finBasis (ZMod 2) U i).property
    rw [factorSignProducts_apply]
    change (∏ q ∈ seedBasisSupports W S i, (bitSign (φ (Pi.single q 1))).toMul) = 1
    rw [← toMul_sum, ← map_sum, ← map_sum, hb, hzero, map_zero]
    rfl
  have hpos := hp z (Or.inl htuple)
  change (bitSign (φ (Pi.single p 1))).toMul = 1 at hpos
  exact (show ∀ a : ZMod 2, (bitSign a).toMul = 1 → a = 0 by decide) _ hpos

/-- The local sign is fixed precisely when its coordinate lies in the seed
intersection and its sign on the representative is positive. -/
theorem classSignFixed_iff_basis (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (p : A.primeFactors.erase 2) :
    classSignFixed W A u p ↔
      Pi.single p (1 : ZMod 2) ∈ seedClassIntersection W (A.primeFactors.erase 2) ∧
        primeFactorSignMap (A.primeFactors.erase 2) (Finset.erase_subset _ _) u p = 1 := by
  constructor
  · intro h
    exact
      ⟨basis_mem_of_classSignFixed W A u p h,
        h (primeFactorSignMap (A.primeFactors.erase 2) (Finset.erase_subset _ _) u) (Or.inr rfl)⟩
  · rintro ⟨hm, hu⟩
    exact classSignFixed_of_basis_mem W A u p hm hu

/-- Decide whether a coordinate is fixed by checking the finite set of sign tuples. -/
noncomputable instance classSignFixedDecidable (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ)
    (p : A.primeFactors.erase 2) : Decidable (classSignFixed W A u p) := by
  unfold classSignFixed
  infer_instance

/-- CRT realizes every admissible tuple. Hence the finite sign test exactly
detects whether the local projection has positive sign throughout the subgroup. -/
theorem classSignFixed_iff (W : Finset ℕ) (A : ℕ) [NeZero A] (u : (ZMod A)ˣ)
    (p : A.primeFactors.erase 2) :
    classSignFixed W A u p ↔
      ∀ x : classSignSubgroup W A u,
        primeFactorSignMap A.primeFactors (fun _ h ↦ h) x.val
            ⟨p.val, Finset.mem_of_mem_erase p.property⟩ =
          1 := by
  let S := A.primeFactors.erase 2
  let χ := primeFactorSignMap S (Finset.erase_subset _ _)
  have hc (x : (ZMod A)ˣ) :
    χ x p =
      primeFactorSignMap A.primeFactors (fun _ h ↦ h) x
        ⟨p.val, Finset.mem_of_mem_erase p.property⟩ := by
    simp only [χ, primeFactorSignMap_apply]
  constructor
  · intro h x
    rw [← hc]
    exact h (χ x.val) (mem_sign_zpowers.mp x.property)
  · intro h z hz
    obtain ⟨x, hx⟩ :=
      primeFactorSignMap_surjective S (Finset.erase_subset _ _)
        (fun _ h ↦ (Finset.mem_erase.mp h).1) z
    have hxH : x ∈ classSignSubgroup W A u := by
      change
        factorSignProducts (seedBasisSupports W S) (χ x) ∈ Subgroup.zpowers (classSeedSignMap W A u)
      rw [hx]
      exact mem_sign_zpowers.mpr hz
    rw [← hx, hc]
    exact h ⟨x, hxH⟩

/-- The local group order available in a realized class subgroup. An odd factor
has half-order when its sign is always positive, and full order otherwise. -/
noncomputable def classLocalOrder (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ) (p : ℕ) : ℕ :=
  if hp : p ∈ A.primeFactors then
    if h₂ : p ≠ 2 then
      if classSignFixed W A u ⟨p, Finset.mem_erase.mpr ⟨h₂, hp⟩⟩ then p / 2 else p - 1
    else p - 1
  else 1

/-- Compute the same local order using a single subspace membership test and
the representative's sign instead of enumerating all admissible sign tuples. -/
theorem classLocalOrder_eq_linear (W : Finset ℕ) (A : ℕ) (u : (ZMod A)ˣ) {p : ℕ}
    (hp : p ∈ A.primeFactors.erase 2) :
    let fixed : Prop :=
      Pi.single (⟨p, hp⟩ : A.primeFactors.erase 2) (1 : ZMod 2) ∈
          seedClassIntersection W (A.primeFactors.erase 2) ∧
        primeFactorSignMap (A.primeFactors.erase 2) (Finset.erase_subset _ _) u ⟨p, hp⟩ = 1
    letI := Classical.propDecidable fixed
    classLocalOrder W A u p = if fixed then p / 2 else p - 1 := by
  intro fixed
  let _ : Decidable fixed := Classical.propDecidable fixed
  obtain ⟨h₂, hA⟩ := Finset.mem_erase.mp hp
  rw [classLocalOrder, dite_eq_left hA, dite_eq_left h₂]
  exact if_congr (classSignFixed_iff_basis W A u _) rfl rfl

/-- For a natural representative, a half-order can be detected from the shared
base square-class span and one ordinary Jacobi symbol. The span test is independent
of the modulus and can be reused across classes. -/
theorem classLocalOrder_eq_base_span (W : Finset ℕ) (A n : ℕ) (hn : n.Coprime A) {p : ℕ}
    (hp : p ∈ A.primeFactors.erase 2) :
    let fixed : Prop :=
      squareClassVector p ∈
          Submodule.span (ZMod 2) (Set.range fun b : W ↦ squareClassVector b.val) ∧
        jacobiSym (n : ℤ) p = 1
    letI := Classical.propDecidable fixed
    classLocalOrder W A (ZMod.unitOfCoprime n hn) p = if fixed then p / 2 else p - 1 := by
  intro fixed
  let _ : Decidable fixed := Classical.propDecidable fixed
  obtain ⟨h₂, hA⟩ := Finset.mem_erase.mp hp
  let S := A.primeFactors.erase 2
  let q : S := ⟨p, hp⟩
  let v := ZMod.unitOfCoprime n hn
  have hsign :
    primeFactorSignMap S (Finset.erase_subset _ _) v q = 1 ↔ jacobiSym (n : ℤ) p = 1 := by
    have he := factorSignProducts_label S (Finset.erase_subset _ _) hn {q}
    rw [Finset.prod_singleton, Finset.prod_singleton] at he
    change (primeFactorSignMap S (Finset.erase_subset _ _) v q : ℤ) = _ at he
    constructor
    · intro h
      rw [h, Units.val_one] at he
      exact he.symm
    · intro h
      exact Units.ext (he.trans (h.trans Units.val_one.symm))
  rw [classLocalOrder, dite_eq_left hA, dite_eq_left h₂]
  apply if_congr _ rfl rfl
  exact
    (classSignFixed_iff_basis W A v q).trans
      (and_congr (seed_single_mem_iff W S q (Nat.prime_of_mem_primeFactors hA)) hsign)

/-- For a squarefree reduced modulus the class subgroup exponent is exactly
the lcm of its local projection orders. CRT lifts every unit of the positive
kernel, and every local unit when the class also admits a negative sign. -/
theorem exponent_classSignSubgroup (W : Finset ℕ) (A : ℕ) [NeZero A] (hsq : Squarefree A)
    (u : (ZMod A)ˣ) :
    Monoid.exponent (classSignSubgroup W A u) = A.primeFactors.lcm (classLocalOrder W A u) := by
  classical
  let H := classSignSubgroup W A u
  let sign := primeFactorSignMap A.primeFactors (fun _ h ↦ h)
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    apply Subtype.ext
    apply unit_pow_lcm_of_local hsq x.val
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.property
    let _ : NeZero p.val := ⟨hp.ne_zero⟩
    rw [classLocalOrder, dite_eq_left p.property]
    have hfull : (primeFactorUnitsMap A.primeFactors (fun _ h ↦ h) x.val p) ^ (p.val - 1) = 1 := by
      rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
      exact pow_card_eq_one
    by_cases h₂ : p.val ≠ 2
    · rw [dite_eq_left h₂]
      split
      · rename_i h
        apply primeLegendre_half_pow hp h₂
        rw [primeFactorUnitsMap_apply, ← primeFactorSignMap_apply]
        exact (classSignFixed_iff W A u _).mp h x
      · exact hfull
    · rw [dite_eq_right h₂]
      exact hfull
  apply Finset.lcm_dvd
  intro p hp
  let q : A.primeFactors := ⟨p, hp⟩
  let pp := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨pp⟩
  have hpow (w : (ZMod p)ˣ) (hz : primeLegendreUnits p pp w = 1 ∨ ∃ x : H, sign x.val q = -1) :
    w ^ Monoid.exponent H = 1 := by
    obtain ⟨y, hy⟩ := classSign_local_lift_of_sign W A u q w hz
    rw [primeFactorUnitsMap_apply] at hy
    rw [← hy, ← map_pow, Subgroup.pow_exponent_eq_one y.property, map_one]
  rw [classLocalOrder, dite_eq_left hp]
  by_cases h₂ : p ≠ 2
  · rw [dite_eq_left h₂]
    split
    · obtain ⟨j, hj⟩ := pp.odd_of_ne_two h₂
      have he : p / 2 = (p - 1) / 2 := by
        rw [hj, Nat.add_sub_cancel, Nat.mul_add_div (by decide : 0 < 2),
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact Nat.add_zero j
      rw [he, ← exponent_primeLegendre_ker pp h₂]
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro w
      exact Subtype.ext (hpow w.val (Or.inl w.property))
    · rename_i h
      have hn : ∃ x : H, sign x.val q = -1 := by
        have hf : ¬∀ x : H, sign x.val q = 1 := fun hf ↦ h ((classSignFixed_iff W A u _).mpr hf)
        obtain ⟨x, hx⟩ := not_forall.mp hf
        exact ⟨x, (Int.units_eq_one_or _).resolve_left hx⟩
      rw [← Nat.totient_prime pp, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ←
        IsCyclic.exponent_eq_card]
      exact Monoid.exponent_dvd_of_forall_pow_eq_one (fun w ↦ hpow w (Or.inr hn))
  · rw [dite_eq_right h₂, not_ne_iff.mp h₂]
    exact one_dvd _

/-- On a nonempty class with a coprime representative, the cap uses precisely
the CRT lcm and the explicit order of the corresponding sign subgroup. -/
theorem classSignProductCap_eq_lcm (W : Finset ℕ) (A : ℕ) [NeZero A] (hsq : Squarefree A)
    (P : Finset ℕ) (hP : P.Nonempty) (hp : (P.min' hP).Coprime A) :
    let u := ZMod.unitOfCoprime (P.min' hP) hp
    let N :=
      (A.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W (A.primeFactors.erase 2))) *
        (if classSeedSignMap W A u = 1 then 1 else 2)
    classSignProductCap W A P =
      max 1 (subgroupProductCap (A.primeFactors.lcm (classLocalOrder W A u)) N) := by
  intro u N
  rw [classSignProductCap, dite_eq_left hP, dite_eq_left hp]
  dsimp only
  rw [exponent_classSignSubgroup W A hsq, card_classSignSubgroup W A]

/-- A certificate for the class threshold using the lcm of local orders, with
half-orders at coordinates recovered by positive products of representative signs. -/
theorem classSignProductCap_le_lcm (W : Finset ℕ) (A : ℕ) [NeZero A] (hsq : Squarefree A)
    (P F : Finset ℕ) (hP : P.Nonempty) (hp : (P.min' hP).Coprime A) :
    let u := ZMod.unitOfCoprime (P.min' hP) hp
    let S := A.primeFactors.erase 2
    let N :=
      (A.totient / 2 ^ Module.finrank (ZMod 2) (seedClassIntersection W S)) *
        (if classSeedSignMap W A u = 1 then 1 else 2)
    let m := A.primeFactors.lcm (fun p ↦ if p ∈ F then p / 2 else p - 1)
    (∀ p ∈ F,
        ∃ (hp : p ∈ S),
          ∃ J,
            (∀ q,
                (J.filter (fun i ↦ q ∈ seedBasisSupports W S i)).card % 2 =
                  if q = ⟨p, hp⟩ then 1 else 0) ∧
              (∏ i ∈ J, classSeedSignMap W A u i) = 1) →
      classSignProductCap W A P ≤ max 1 (subgroupProductCap (min m N) N) := by
  intro u S N m hF
  apply classSignProductCap_le_certified W A P hP hp
  · exact classSign_pow_lcm W A hsq u F hF
  · apply Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_)
    intro p hpA
    have hlo := (Nat.prime_of_mem_primeFactors hpA).two_le
    split
    · exact (Nat.div_pos hlo (by decide)).ne'
    · exact (Nat.sub_pos_of_lt ((by decide : 1 < 2).trans_le hlo)).ne'

end PseudoPrime.PrimeTest.MillerRabin.AGP
