/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LegendreSignature
public import PseudoPrime.PrimeTest.MillerRabin.AGP.ProgressionNormalization

/-! # Certified subgroup bounds for AGP subset products -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Reduction to each selected prime factor gives a homomorphism from the
units modulo `L` to the product of the local unit groups. -/
def primeFactorUnitsMap {L : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) :
    (ZMod L)ˣ →* (∀ p : S, (ZMod p.val)ˣ)
    where
  toFun u p := ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property)) u
  map_one' := funext fun _ ↦ map_one _
  map_mul' u v := funext fun _ ↦ map_mul _ u v

/-- CRT prescribes the local units at distinct selected primes. First build
a unit modulo their product, then lift it along the surjective reduction
from the units modulo the nonzero modulus `L`. -/
theorem primeFactorUnitsMap_surjective {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors) :
    Function.Surjective (primeFactorUnitsMap S hS) := by
  classical
  intro v
  let D := S.prod id
  let a (p : ℕ) := if hp : p ∈ S then (↑(v ⟨p, hp⟩) : ZMod p).val else 0
  have hprime (p : ℕ) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors (hS hp)
  have hdvd : D ∣ L :=
    (Finset.prod_dvd_prod_of_subset S L.primeFactors id hS).trans (Nat.prod_primeFactors_dvd L)
  obtain ⟨n, hn⟩ :=
    Nat.chineseRemainderOfFinset a id S (fun p hp ↦ (hprime p hp).ne_zero)
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  have hres (p : S) : (n : ZMod p.val) = v p := by
    let : NeZero p.val := ⟨(hprime p.val p.property).ne_zero⟩
    have h := (ZMod.natCast_eq_natCast_iff n (a p.val) p.val).mpr (hn p.val p.property)
    simpa only [a, dite_eq_left p.property, ZMod.natCast_zmod_val] using h
  have hcop : n.Coprime D :=
    Nat.Coprime.prod_right fun p hp ↦
      (ZMod.isUnit_iff_coprime n p).mp ((hres ⟨p, hp⟩).symm ▸ (v ⟨p, hp⟩).isUnit)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime n hcop)
  refine ⟨u, funext fun p ↦ ?_⟩
  have hpD : p.val ∣ D := Finset.dvd_prod_of_mem id p.property
  change ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property)) u = v p
  rw [show Nat.dvd_of_mem_primeFactors (hS p.property) = hpD.trans hdvd from rfl, ←
    ZMod.unitsMap_comp hpD hdvd, MonoidHom.comp_apply, hu]
  apply Units.ext
  change ZMod.castHom hpD (ZMod p.val) (↑(ZMod.unitOfCoprime n hcop) : ZMod D) = _
  rw [ZMod.coe_unitOfCoprime, map_natCast]
  exact hres p

/-- The quadratic character on the units modulo a prime, with codomain
the two units of the integers. Mapping into units records nonvanishing. -/
noncomputable def primeLegendreUnits (p : ℕ) (hp : p.Prime) : (ZMod p)ˣ →* ℤˣ := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ((quadraticChar (ZMod p)).toMonoidHom.comp (Units.coeHom (ZMod p))).toHomUnits

/-- At an odd prime the quadratic character on units attains both signs.
The negative sign is represented by a nonsquare, which is nonzero. -/
theorem primeLegendreUnits_surjective {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    Function.Surjective (primeLegendreUnits p hp) := by
  let : Fact p.Prime := ⟨hp⟩
  intro v
  rcases Int.units_eq_one_or v with h | h
  · exact ⟨1, (map_one _).trans h.symm⟩
  · obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hodd)
    have hx₀ : x ≠ 0 := fun he ↦ by
      rw [he, quadraticChar_zero] at hx
      exact (by decide : (0 : ℤ) ≠ -1) hx
    refine ⟨Units.mk0 x hx₀, ?_⟩
    rw [h]
    exact Units.ext hx

/-- Collect the Legendre signs at the selected prime factors of `L`.
The coordinate maps reduce a modular unit before taking its quadratic character. -/
noncomputable def primeFactorSignMap {L : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) :
    (ZMod L)ˣ →* (S → ℤˣ)
    where
  toFun u p :=
    primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors (hS p.property))
      (primeFactorUnitsMap S hS u p)
  map_one' :=
    funext fun p ↦ by
      rw [map_one]; exact map_one _
  map_mul' u v :=
    funext fun p ↦ by
      rw [map_mul]; exact map_mul _ _ _

/-- The Legendre coordinate at a prime factor depends only on reduction to that factor. -/
theorem primeFactorSignMap_apply {L : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) (u : (ZMod L)ˣ)
    (p : S) :
    primeFactorSignMap S hS u p =
      primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors (hS p.property))
        (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property)) u) := by
  rfl

/-- A local-unit coordinate depends only on the prime factor being selected. -/
theorem primeFactorUnitsMap_apply {L : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) (u : (ZMod L)ˣ)
    (p : S) :
    primeFactorUnitsMap S hS u p =
      ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property)) u := by
  rfl

/-- Euler's criterion annihilates a positive-sign unit modulo an odd prime
at half the local group order. -/
theorem primeLegendre_half_pow {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (u : (ZMod p)ˣ)
    (hs : primeLegendreUnits p hp u = 1) : u ^ (p / 2) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : quadraticChar (ZMod p) (u : ZMod p) = 1 := congrArg Units.val hs
  apply Units.ext
  have he :=
    quadraticChar_eq_pow_of_char_ne_two' (ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hodd) (u : ZMod p)
  simpa only [h, Int.cast_one, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using he.symm

/-- At every positive coordinate of the generating signature, the entire CRT
preimage has local exponent dividing half the prime's unit group order. -/
theorem sign_preimage_half_pow {L : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) (v : S → ℤˣ) (p : S)
    (hodd : p.val ≠ 2) (hv : v p = 1) (u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS)) :
    (primeFactorUnitsMap S hS u.val p) ^ (p.val / 2) = 1 := by
  apply primeLegendre_half_pow (Nat.prime_of_mem_primeFactors (hS p.property)) hodd
  obtain ⟨n, hn⟩ := u.property
  change primeFactorSignMap S hS u.val p = 1
  rw [← hn]
  change (v p) ^ n = 1
  rw [hv, one_zpow]

/-- For a squarefree modulus, reduction at all prime factors is bijective on
units. CRT gives surjectivity and the totient product gives equal cardinalities. -/
theorem primeFactorUnitsMap_bijective {L : ℕ} [NeZero L] (hsq : Squarefree L) :
    Function.Bijective (primeFactorUnitsMap L.primeFactors (fun _ h ↦ h)) := by
  classical
  let (p : L.primeFactors) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨primeFactorUnitsMap_surjective _ _, ?_⟩
  rw [Fintype.card_pi, ZMod.card_units_eq_totient, Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hsq, Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]
  simp only [ZMod.card_units_eq_totient, Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun p hp ↦ (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm

/-- Coordinate power bounds annihilate a unit of a squarefree modulus at their
lcm. CRT injectivity transfers the local identities back to the original unit. -/
theorem unit_pow_lcm_of_local {L : ℕ} [NeZero L] (hsq : Squarefree L) (u : (ZMod L)ˣ) (m : ℕ → ℕ)
    (h : ∀ p : L.primeFactors, (primeFactorUnitsMap L.primeFactors (fun _ h ↦ h) u p) ^ m p = 1) :
    u ^ L.primeFactors.lcm m = 1 := by
  apply (primeFactorUnitsMap_bijective hsq).1
  rw [map_pow, map_one]
  funext p
  obtain ⟨a, ha⟩ := Finset.dvd_lcm (f := m) p.property
  change (primeFactorUnitsMap L.primeFactors _ u p) ^ L.primeFactors.lcm m = 1
  rw [ha, pow_mul, h p, one_pow]

/-- For a squarefree modulus, positive selected signs use the local half-order.
The lcm with the full orders at the remaining primes annihilates the sign subgroup. -/
theorem sign_preimage_pow_lcm {L : ℕ} [NeZero L] (hsq : Squarefree L) (S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ)
    (u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS)) :
    u ^
        L.primeFactors.lcm
          (fun p ↦ if hp : p ∈ S then if v ⟨p, hp⟩ = 1 then p / 2 else p - 1 else p - 1) =
      1 := by
  apply Subtype.ext
  apply unit_pow_lcm_of_local hsq u.val
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  let : NeZero p.val := ⟨hp.ne_zero⟩
  have hfull (w : (ZMod p.val)ˣ) : w ^ (p.val - 1) = 1 := by
    rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  split_ifs with hs hv
  · exact sign_preimage_half_pow S hS v ⟨p.val, hs⟩ (hodd _ hs) hv u
  · exact hfull _
  · exact hfull _

/-- For a set of odd prime factors of a nonzero modulus, every sign pattern
is attained. Choose one local unit for each sign and lift the tuple by CRT. -/
theorem primeFactorSignMap_surjective {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) : Function.Surjective (primeFactorSignMap S hS) := by
  classical
  intro v
  choose w hw using fun p : S ↦
    primeLegendreUnits_surjective (Nat.prime_of_mem_primeFactors (hS p.property))
      (hodd p.val p.property) (v p)
  obtain ⟨u, hu⟩ := primeFactorUnitsMap_surjective S hS w
  exact ⟨u, funext fun p ↦ (congrArg _ (congrFun hu p)).trans (hw p)⟩

/-- A local unit occurs at a selected coordinate of the CRT sign subgroup exactly
when its sign occurs in the cyclic group generated by that coordinate's sign.
Lift the same power of the full signature and replace its chosen local unit. -/
theorem sign_preimage_coordinate_iff {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) (p : S) (w : (ZMod p.val)ˣ) :
    (∃ u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS),
        primeFactorUnitsMap S hS u.val p = w) ↔
      primeLegendreUnits p.val (Nat.prime_of_mem_primeFactors (hS p.property)) w ∈
        Subgroup.zpowers (v p) := by
  classical
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨n, hn⟩ := u.property
    exact ⟨n, congrFun hn p⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := primeFactorSignMap_surjective S hS hodd (v ^ n)
    let f := Function.update (primeFactorUnitsMap S hS a) p w
    obtain ⟨u, hu⟩ := primeFactorUnitsMap_surjective S hS f
    have hsign : primeFactorSignMap S hS u = v ^ n := by
      funext q
      change
        primeLegendreUnits _ (Nat.prime_of_mem_primeFactors (hS q.property))
            (primeFactorUnitsMap S hS u q) =
          _
      rw [hu]
      by_cases h : q = p
      · subst q
        rw [show f p = w from Function.update_self ..]
        exact hn.symm
      · rw [show f q = _ from Function.update_of_ne h ..]
        exact congrFun ha q
    exact ⟨⟨u, n, hsign.symm⟩, (congrFun hu p).trans (Function.update_self ..)⟩

/-- At a negative coordinate the CRT sign subgroup projects onto all local
units: the two possible signs are the zeroth and first powers of minus one. -/
theorem sign_preimage_surj_of_neg {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) (p : S) (hv : v p = -1) :
    Function.Surjective
      (fun u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS) ↦
        primeFactorUnitsMap S hS u.val p) := by
  intro w
  apply (sign_preimage_coordinate_iff S hS hodd v p w).mpr
  rcases
    Int.units_eq_one_or
      (primeLegendreUnits _ (Nat.prime_of_mem_primeFactors (hS p.property)) w) with
    h | h
  · exact h ▸ (Subgroup.zpowers (v p)).one_mem
  · exact (hv.trans h.symm) ▸ Subgroup.mem_zpowers (v p)

/-- The positive Legendre kernel at an odd prime is cyclic of index two,
so its exponent is exactly half the order of the full local unit group. -/
theorem exponent_primeLegendre_ker {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    Monoid.exponent (primeLegendreUnits p hp).ker = (p - 1) / 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := Subgroup.card_ker_mul_card_of_surjective (primeLegendreUnits_surjective hp hodd)
  rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime hp] at hc
  rw [IsCyclic.exponent_eq_card, ← hc, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- Every selected coordinate contains the positive local kernel, independently
of the generating sign. Its half-order therefore divides the subgroup exponent. -/
theorem half_order_dvd_sign_exponent {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) (p : S) :
    (p.val - 1) / 2 ∣ Monoid.exponent ((Subgroup.zpowers v).comap (primeFactorSignMap S hS)) := by
  let hp := Nat.prime_of_mem_primeFactors (hS p.property)
  rw [← exponent_primeLegendre_ker hp (hodd _ p.property)]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro w
  obtain ⟨u, hu⟩ :=
    (sign_preimage_coordinate_iff S hS hodd v p w.val).mpr
      (w.property.symm ▸ (Subgroup.zpowers (v p)).one_mem)
  apply Subtype.ext
  let f := ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property))
  change f u.val = w.val at hu
  change w.val ^ _ = 1
  rw [← hu, ← map_pow, Subgroup.pow_exponent_eq_one u.property, map_one]

/-- A negative coordinate projects onto the full cyclic local unit group, so its
order divides the exponent of the CRT sign subgroup. -/
theorem full_order_dvd_sign_exponent {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) (p : S) (hv : v p = -1) :
    p.val - 1 ∣ Monoid.exponent ((Subgroup.zpowers v).comap (primeFactorSignMap S hS)) := by
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors (hS p.property)⟩
  rw [← Nat.totient_prime (Nat.prime_of_mem_primeFactors (hS p.property)), ←
    ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro w
  obtain ⟨u, hu⟩ := sign_preimage_surj_of_neg S hS hodd v p hv w
  change ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hS p.property)) u.val = w at hu
  rw [← hu, ← map_pow, Subgroup.pow_exponent_eq_one u.property, map_one]

/-- At an unselected prime factor every local unit lifts with trivial signature.
Prescribe that unit at the given coordinate and one at all other factors by CRT. -/
theorem sign_preimage_surj_of_notMem {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (v : S → ℤˣ) (p : L.primeFactors) (hp : p.val ∉ S) :
    Function.Surjective
      (fun u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS) ↦
        primeFactorUnitsMap L.primeFactors (fun _ h ↦ h) u.val p) := by
  classical
  intro w
  let f := Function.update (fun q : L.primeFactors ↦ (1 : (ZMod q.val)ˣ)) p w
  obtain ⟨u, hu⟩ := primeFactorUnitsMap_surjective L.primeFactors (fun _ h ↦ h) f
  have hsign : primeFactorSignMap S hS u = 1 := by
    funext q
    let r : L.primeFactors := ⟨q.val, hS q.property⟩
    have hr : r ≠ p := fun he ↦ hp ((congrArg Subtype.val he) ▸ q.property)
    change
      primeLegendreUnits _ (Nat.prime_of_mem_primeFactors (hS q.property))
          (primeFactorUnitsMap L.primeFactors (fun _ h ↦ h) u r) =
        1
    rw [hu, show f r = 1 from Function.update_of_ne hr .., map_one]
  have hm : primeFactorSignMap S hS u ∈ Subgroup.zpowers v :=
    hsign.symm ▸ (Subgroup.zpowers v).one_mem
  exact ⟨⟨u, hm⟩, (congrFun hu p).trans (Function.update_self ..)⟩

/-- The exponent of the CRT sign subgroup for squarefree L is the lcm of the
local half-orders at positive selected coordinates and full orders elsewhere. -/
theorem exponent_sign_preimage_eq_lcm {L : ℕ} [NeZero L] (hsq : Squarefree L) (S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) :
    Monoid.exponent ((Subgroup.zpowers v).comap (primeFactorSignMap S hS)) =
      L.primeFactors.lcm
        (fun p ↦ if hp : p ∈ S then if v ⟨p, hp⟩ = 1 then p / 2 else p - 1 else p - 1) := by
  apply
    Nat.dvd_antisymm
      (Monoid.exponent_dvd_of_forall_pow_eq_one (sign_preimage_pow_lcm hsq S hS hodd v))
  apply Finset.lcm_dvd
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  split_ifs with hs hv
  · have he := (hprime.odd_of_ne_two (hodd p hs))
    obtain ⟨j, hj⟩ := he
    have hdiv : p / 2 = (p - 1) / 2 := by
      rw [hj, Nat.add_sub_cancel, Nat.mul_add_div (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact Nat.add_zero j
    rw [hdiv]
    exact half_order_dvd_sign_exponent S hS hodd v ⟨p, hs⟩
  · exact full_order_dvd_sign_exponent S hS hodd v ⟨p, hs⟩ ((Int.units_eq_one_or _).resolve_left hv)
  · let : Fact p.Prime := ⟨hprime⟩
    rw [← Nat.totient_prime hprime, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ←
      IsCyclic.exponent_eq_card]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro w
    obtain ⟨u, hu⟩ := sign_preimage_surj_of_notMem S hS v ⟨p, hp⟩ hs w
    change ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) u.val = w at hu
    rw [← hu, ← map_pow, Subgroup.pow_exponent_eq_one u.property, map_one]

/-- For a surjective homomorphism of finite groups, the preimage of the
cyclic subgroup generated by a common image has size equal to the kernel
size times the order of that image. Equality of subgroup indices proves the formula. -/
theorem card_preimage_cyclic {G A : Type*} [Group G] [Group A] [Finite G] [Finite A] (χ : G →* A)
    (hχ : Function.Surjective χ) (v : A) :
    Nat.card ((Subgroup.zpowers v).comap χ) = Nat.card χ.ker * orderOf v := by
  let H := Subgroup.zpowers v
  have hi := H.index_comap_of_surjective hχ
  apply Nat.eq_of_mul_eq_mul_right (Subgroup.index_pos (H := H))
  calc
    Nat.card (H.comap χ) * H.index = Nat.card G := by rw [← hi, Subgroup.card_mul_index]
    _ = (Nat.card χ.ker * Nat.card H) * H.index := by
      rw [mul_assoc, Subgroup.card_mul_index, Subgroup.card_ker_mul_card_of_surjective hχ]
    _ = _ := by rw [Nat.card_zpowers]

/-- A common image in a finite sign quotient costs one kernel coset when
it is trivial and two when its square is one and the image is nontrivial.
The preimage of its cyclic subgroup is a certificate containing all labels. -/
theorem card_preimage_sign {G A : Type*} [Group G] [Group A] [Finite G] [Finite A] (χ : G →* A)
    (hχ : Function.Surjective χ) (v : A) [Decidable (v = 1)] (hv : v ^ 2 = 1) :
    Nat.card ((Subgroup.zpowers v).comap χ) = Nat.card χ.ker * (if v = 1 then 1 else 2) := by
  classical
  rw [card_preimage_cyclic χ hχ]
  by_cases he : v = 1
  · rw [ite_eq_left he, he, orderOf_one]
  · rw [ite_eq_right he]
    have hd := orderOf_dvd_of_pow_eq_one hv
    have hn : orderOf v ≠ 1 := fun h ↦ he (orderOf_eq_one_iff.mp h)
    rw [(Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hn]

/-- At a natural label coprime to `L`, the sign map in each coordinate
is the Legendre symbol of that label modulo the corresponding prime. -/
theorem primeFactorSignMap_label {L n : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hn : n.Coprime L) (p : S) :
    (primeFactorSignMap S hS (ZMod.unitOfCoprime n hn) p : ℤ) =
      @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors (hS p.property)⟩ (n : ℤ) := by
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors (hS p.property)⟩
  change
    quadraticChar (ZMod p.val)
        (ZMod.castHom (Nat.dvd_of_mem_primeFactors (hS p.property)) (ZMod p.val)
          (↑(ZMod.unitOfCoprime n hn) : ZMod L)) =
      _
  rw [ZMod.coe_unitOfCoprime, map_natCast]
  simp only [legendreSym, Int.cast_natCast]

/-- Multiply a shared CRT sign by each selected coordinate. For coordinates
3, 5 and 7 with shared coordinate 3 this gives the characters for 15 and 21. -/
def sharedSignProducts {ι κ : Type*} (r : ι) (j : κ → ι) : (ι → ℤˣ) →* (κ → ℤˣ) where
  toFun u i := u r * u (j i)
  map_one' := funext fun _ ↦ one_mul _
  map_mul' u v :=
    funext fun i ↦ by
      change (u r * v r) * (u (j i) * v (j i)) = (u r * u (j i)) * (v r * v (j i))
      ac_rfl

/-- Distinct selected coordinates different from the shared one yield independent
product signs: prescribe each selected sign and set the shared sign to one. -/
theorem sharedSignProducts_surjective {ι κ : Type*} (r : ι) (j : κ → ι) (hj : Function.Injective j)
    (hr : ∀ i, j i ≠ r) : Function.Surjective (sharedSignProducts r j) := by
  classical
  intro v
  let u (a : ι) : ℤˣ := if h : ∃ i, j i = a then v h.choose else 1
  refine ⟨u, funext fun i ↦ ?_⟩
  have h : ∃ k, j k = j i := ⟨i, rfl⟩
  have hn : ¬∃ i, j i = r := fun ⟨k, he⟩ ↦ hr k he
  change u r * u (j i) = v i
  rw [show u r = 1 by simp only [u, dite_eq_right hn], one_mul]
  exact (dite_eq_left h).trans (congrArg v (hj h.choose_spec))

/-- A surjective family of h product signs on modular units has kernel size φ(L)/2^h.
The preimage of the cyclic subgroup of a common signature contains one or two cosets. -/
theorem card_product_sign_preimage {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (χ : (ZMod L)ˣ →* (ι → ℤˣ)) (hχ : Function.Surjective χ) (v : ι → ℤˣ) [Decidable (v = 1)] :
    Nat.card ((Subgroup.zpowers v).comap χ) =
      (L.totient / 2 ^ Fintype.card ι) * (if v = 1 then 1 else 2) := by
  classical
  have hv : v ^ 2 = 1 := by
    funext i
    change v i ^ 2 = 1
    rcases Int.units_eq_one_or (v i) with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  have hc := Subgroup.card_ker_mul_card_of_surjective hχ
  rw [Nat.card_eq_fintype_card (α := ι → ℤˣ), Fintype.card_fun, Fintype.card_units_int,
    Nat.card_eq_fintype_card (α := (ZMod L)ˣ), ZMod.card_units_eq_totient] at hc
  rw [card_preimage_sign χ hχ v hv, ← hc, Nat.mul_div_cancel _ (pow_pos zero_lt_two _)]

/-- For selected odd CRT factors, shared-coordinate product signs give a
surjective quotient. Its common-signature preimage has the exact product-sign order. -/
theorem card_shared_sign_preimage {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) {ι : Type*} [Fintype ι] (r : S) (j : ι → S) (hj : Function.Injective j)
    (hr : ∀ i, j i ≠ r) (v : ι → ℤˣ) [Decidable (v = 1)] :
    Nat.card
        ((Subgroup.zpowers v).comap ((sharedSignProducts r j).comp (primeFactorSignMap S hS))) =
      (L.totient / 2 ^ Fintype.card ι) * (if v = 1 then 1 else 2) := by
  exact
    card_product_sign_preimage _
      ((sharedSignProducts_surjective r j hj hr).comp (primeFactorSignMap_surjective S hS hodd)) v

/-- The product-sign coordinate of a natural unit label is its Jacobi symbol at
the product of the two seed primes. This identifies the CRT quotient with the
reversed coordinates recovered from square-class certificates. -/
theorem sharedSignProducts_label {L n : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors) {ι : Type*}
    (r : S) (j : ι → S) (hn : n.Coprime L) (i : ι) :
    (((sharedSignProducts r j).comp (primeFactorSignMap S hS) (ZMod.unitOfCoprime n hn) i : ℤˣ) :
        ℤ) =
      jacobiSym (n : ℤ) (r.val * (j i).val) := by
  change
    ((primeFactorSignMap S hS (ZMod.unitOfCoprime n hn) r *
            primeFactorSignMap S hS (ZMod.unitOfCoprime n hn) (j i) :
          ℤˣ) :
        ℤ) =
      _
  rw [Units.val_mul, primeFactorSignMap_label, primeFactorSignMap_label,
    jacobiSym.mul_right' _ (Nat.prime_of_mem_primeFactors (hS r.property)).ne_zero
      (Nat.prime_of_mem_primeFactors (hS (j i).property)).ne_zero,
    jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]

/-- Candidates three modulo four with the same signature on V have the same
CRT product-sign image whenever all selected prime products occur in a generated
family of bases W avoided by both candidates. -/
theorem sharedSignProducts_eq_of_signature {L p q : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    {ι : Type*} (r : S) (j : ι → S) (hodd : ∀ a ∈ S, a ≠ 2) (hp : p.Prime) (hq : q.Prime)
    (hpL : p.Coprime L) (hqL : q.Coprime L) (hp₄ : p % 4 = 3) (hq₄ : q % 4 = 3) {V W : Finset ℕ}
    (hVW : V ⊆ W) (hgen : GeneratesSquareClasses V W) (hpW : ∀ b ∈ W, ¬p ∣ b)
    (hqW : ∀ b ∈ W, ¬q ∣ b) (hw : ∀ i, r.val * (j i).val ∈ W)
    (hsign : ∀ a ∈ V, @legendreSym p ⟨hp⟩ (a : ℤ) = @legendreSym q ⟨hq⟩ (a : ℤ)) :
    let χ := (sharedSignProducts r j).comp (primeFactorSignMap S hS)
    χ (ZMod.unitOfCoprime p hpL) = χ (ZMod.unitOfCoprime q hqL) := by
  intro χ
  funext i
  apply Units.ext
  dsimp only [χ]
  rw [sharedSignProducts_label, sharedSignProducts_label]
  have ho (a : S) : Odd a.val :=
    (Nat.prime_of_mem_primeFactors (hS a.property)).odd_of_ne_two (hodd a.val a.property)
  exact
    jacobi_eq_of_square_classes hp hq hp₄ hq₄ hVW hgen hpW hqW hsign (hw i)
      (Nat.odd_iff.mp ((ho r).mul (ho (j i))))

/-- The CRT sign quotient has order `2 ^ S.card`. Its kernel has order
`φ(L) / 2 ^ S.card`, and a common pattern enlarges this by a factor of
one or two according to whether the pattern is trivial. -/
theorem card_primeFactorSign_preimage {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) [Decidable (v = 1)] :
    Nat.card ((Subgroup.zpowers v).comap (primeFactorSignMap S hS)) =
      (L.totient / 2 ^ S.card) * (if v = 1 then 1 else 2) := by
  classical
  let χ := primeFactorSignMap S hS
  have hχ := primeFactorSignMap_surjective S hS hodd
  have hv : v ^ 2 = 1 := by
    funext p
    change v p ^ 2 = 1
    rcases Int.units_eq_one_or (v p) with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  have hcard := Subgroup.card_ker_mul_card_of_surjective hχ
  rw [Nat.card_eq_fintype_card (α := S → ℤˣ), Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_coe, Nat.card_eq_fintype_card (α := (ZMod L)ˣ),
    ZMod.card_units_eq_totient] at hcard
  have hk : Nat.card χ.ker = L.totient / 2 ^ S.card := by
    rw [← hcard, Nat.mul_div_cancel _ (pow_pos (by decide : 0 < (2 : ℕ)) _)]
  rw [card_preimage_sign _ hχ v hv, ← hk]

/-- The segment length for a group whose elements are killed by `m`
and whose order is at most `N`. -/
noncomputable def subgroupProductCap (m N : ℕ) : ℕ :=
  ⌊(m : ℝ) * Real.log ((N : ℝ) / m)⌋₊ + m

/-- Evaluate the segment cap of a realized CRT signature from its local orders and
kernel cosets. This gives the exact threshold used by the Carmichael construction. -/
theorem sign_preimage_cap_eq {L : ℕ} [NeZero L] (hsq : Squarefree L) (S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) [Decidable (v = 1)] :
    let H := (Subgroup.zpowers v).comap (primeFactorSignMap S hS)
    subgroupProductCap (Monoid.exponent H) (Nat.card H) =
      subgroupProductCap
        (L.primeFactors.lcm fun p ↦
          if hp : p ∈ S then if v ⟨p, hp⟩ = 1 then p / 2 else p - 1 else p - 1)
        ((L.totient / 2 ^ S.card) * (if v = 1 then 1 else 2)) := by
  dsimp only
  rw [exponent_sign_preimage_eq_lcm hsq S hS hodd v, card_primeFactorSign_preimage S hS hodd v]

/-- The segment cap is monotone in both positive exponent and group order,
provided the larger exponent is at most the larger order. The inequality
`log t ≤ t - 1` pays for the change in exponent. -/
theorem subgroupProductCap_mono {m M n N : ℕ} (hm : 0 < m) (hmM : m ≤ M) (hnN : n ≤ N) (hmn : m ≤ n)
    (hMN : M ≤ N) : subgroupProductCap m n ≤ subgroupProductCap M N := by
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans_le hmM)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le hmn)
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr ((hm.trans_le hmM).trans_le hMN)
  have hc : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hscale : Real.log ((n : ℝ) / m) ≤ Real.log ((N : ℝ) / m) :=
    Real.log_le_log (div_pos hn₀ hm₀) (div_le_div_of_nonneg_right (by exact_mod_cast hnN) hm₀.le)
  have hsplit : Real.log ((N : ℝ) / m) = Real.log ((N : ℝ) / M) + Real.log ((M : ℝ) / m) := by
    rw [Real.log_div hN₀.ne' hm₀.ne', Real.log_div hN₀.ne' hM₀.ne', Real.log_div hM₀.ne' hm₀.ne']
    ring
  have hlog : 0 ≤ Real.log ((N : ℝ) / M) :=
    Real.log_nonneg
      ((le_div_iff₀ hM₀).mpr
        (by simpa only [one_mul] using (show (M : ℝ) ≤ N by exact_mod_cast hMN)))
  have hcost : (m : ℝ) * Real.log ((M : ℝ) / m) ≤ (M : ℝ) - m := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hM₀ hm₀)) hm₀.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hm₀.ne'] at h
  have hr : (m : ℝ) * Real.log ((n : ℝ) / m) + m ≤ (M : ℝ) * Real.log ((N : ℝ) / M) + M := by
    have hs := mul_le_mul_of_nonneg_left hscale hm₀.le
    rw [hsplit, mul_add] at hs
    linarith only [hs, hcost, mul_le_mul_of_nonneg_right hc hlog]
  simpa only [subgroupProductCap,
    Nat.floor_add_natCast
        (Real.log_nonneg
            ((le_div_iff₀ hm₀).mpr
              (by simpa only [one_mul] using (show (m : ℝ) ≤ n by exact_mod_cast hmn))) |>
          mul_nonneg hm₀.le),
    Nat.floor_add_natCast (mul_nonneg hM₀.le hlog)] using Nat.floor_mono hr

/-- For any subgroup of the units modulo a nonzero `L`, the cap computed
with its own exponent and order is at most the full-unit-group cap. -/
theorem subgroupProductCap_le_totient {L : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ) :
    subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤
      subgroupProductCap (ArithmeticFunction.carmichael L) L.totient := by
  have hcard : Nat.card (ZMod L)ˣ = L.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [ArithmeticFunction.carmichael_eq_exponent', ← hcard]
  exact
    subgroupProductCap_mono Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Monoid.ExponentExists.of_finite.exponent_pos
        (Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective))
      (Nat.card_le_card_of_injective H.subtype H.subtype_injective)
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card)
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card)

/-- The exponent of the subgroup generated by finitely many elements of a
finite commutative group is the least common multiple of their orders.
The power homomorphism kills the subgroup exactly when it kills the generators. -/
theorem exponent_closure_eq_lcm {G : Type*} [CommGroup G] [Finite G] (U : Finset G) :
    Monoid.exponent (Subgroup.closure (↑U : Set G)) = U.lcm orderOf := by
  let H := Subgroup.closure (↑U : Set G)
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    have hker : H ≤ (powMonoidHom (U.lcm orderOf) : G →* G).ker := by
      apply (Subgroup.closure_le _).2
      intro u hu
      change u ^ U.lcm orderOf = 1
      exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hu)
    intro u
    apply Subtype.ext
    exact hker u.prop
  · apply Finset.lcm_dvd
    intro u hu
    let v : H := ⟨u, Subgroup.subset_closure hu⟩
    exact orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val (Monoid.pow_exponent_eq_one v))

/-- The threshold from the generators is at most that from any enclosing
subgroup. Inclusion bounds both the exponent and the group order. -/
theorem generatedProductCap_le {G : Type*} [CommGroup G] [Finite G] (U : Finset G) (H : Subgroup G)
    (hU : (↑U : Set G) ⊆ H) :
    subgroupProductCap (U.lcm orderOf) (Nat.card (Subgroup.closure (↑U : Set G))) ≤
      subgroupProductCap (Monoid.exponent H) (Nat.card H) := by
  rw [← exponent_closure_eq_lcm U]
  have h := (Subgroup.closure_le H).2 hU
  exact
    subgroupProductCap_mono Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Monoid.ExponentExists.of_finite.exponent_pos
        (Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion h) (Subgroup.inclusion_injective h)))
      (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h))
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card)
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card)

/-- The units represented by coprime candidates. Nonunits contribute only
the identity, so the set can be formed before coprimality is certified. -/
def candidateUnits (L : ℕ) (P : Finset ℕ) : Finset (ZMod L)ˣ :=
  P.image fun p ↦ if h : p.Coprime L then ZMod.unitOfCoprime p h else 1

/-- Each coprime candidate gives one of the generators used for the class. -/
theorem mem_candidateUnits {L : ℕ} {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (h : p.Coprime L) :
    ZMod.unitOfCoprime p h ∈ candidateUnits L P := by
  exact Finset.mem_image.mpr ⟨p, hp, dite_eq_left h⟩

/-- To bound the candidate unit set by a subgroup, check only the coprime candidates. -/
theorem candidateUnits_subset {L : ℕ} {P : Finset ℕ} (H : Subgroup (ZMod L)ˣ)
    (hP : ∀ p ∈ P, ∀ h : p.Coprime L, ZMod.unitOfCoprime p h ∈ H) :
    (↑(candidateUnits L P) : Set (ZMod L)ˣ) ⊆ H := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  split
  · rename_i hc
    exact hP p hp hc
  · exact H.one_mem

/-- A finite set containing one and closed under multiplication by each generator
contains the generated subgroup. Translation by each generator is injective on
the finite set, so the forward closure checks also certify inverse closure. -/
theorem card_closure_le_of_mul_checks {G : Type*} [Group G] (U F : Finset G) (h₁ : 1 ∈ F)
    (hstep : ∀ u ∈ U, ∀ x ∈ F, u * x ∈ F) : Nat.card (Subgroup.closure (↑U : Set G)) ≤ F.card := by
  have hinv (u : G) (hu : u ∈ U) (x : G) (hx : x ∈ F) : u⁻¹ * x ∈ F := by
    let e := (Equiv.mulLeft u).toEmbedding
    have hsub : F.map e ⊆ F := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      exact hstep u hu z hz
    have hmap : F.map e = F := Finset.eq_of_subset_of_card_le hsub (Finset.card_map _).ge
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp (hmap.symm ▸ hx)
    change u * y = x at he
    rw [← he, inv_mul_cancel_left]
    exact hy
  let H : Subgroup G :=
    { carrier := {g | ∀ x ∈ F, g * x ∈ F ∧ g⁻¹ * x ∈ F}
      one_mem' := fun x hx ↦ by simpa only [one_mul, inv_one] using And.intro hx hx
      mul_mem' := fun {a b} ha hb x hx ↦ by
        rw [mul_assoc, mul_inv_rev, mul_assoc]
        exact ⟨(ha _ (hb x hx).1).1, (hb _ (ha x hx).2).2⟩
      inv_mem' := fun {a} ha x hx ↦ by
        rw [inv_inv]
        exact (ha x hx).symm }
  have hH : Subgroup.closure (↑U : Set G) ≤ H :=
    (Subgroup.closure_le H).2 (fun u hu x hx ↦ ⟨hstep u hu x hx, hinv u hu x hx⟩)
  let f (u : Subgroup.closure (↑U : Set G)) : F :=
    ⟨u.val, by simpa only [mul_one] using ((hH u.prop) 1 h₁).1⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun v : F ↦ (v : G)) h)
  exact
    (Nat.card_le_card_of_injective f hf).trans_eq
      (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

/-- Apply the finite abelian segment bound inside a certified subgroup
of the modular units. The input supplies membership, an annihilating
power, and a cardinality bound. The product maps back to one modulo `L`. -/
theorem unitProd_one_of_subgroup_cap {L m N : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ) (hm : 0 < m)
    (hmN : m ≤ N) (hpow : ∀ u : H, u ^ m = 1) (hcard : Nat.card H ≤ N) (P : Finset ℕ) (x : ℕ)
    (hcop : ∀ p ∈ P, p.Coprime L) (hmem : ∀ p ∈ P, ∀ h : p.Coprime L, ZMod.unitOfCoprime p h ∈ H)
    (hlarge : subgroupProductCap m N ≤ (P.erase x).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase x ∧
        U.Nonempty ∧ U.card ≤ subgroupProductCap m N ∧ (∏ p ∈ U, (p : ZMod L)) = 1 := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let G := Additive H
  let f (p : ℕ) : H :=
    if hp : p ∈ P then ⟨ZMod.unitOfCoprime p (hcop p hp), hmem p hp (hcop p hp)⟩ else 1
  have hzero (y : G) : m • y = 0 := by
    change Additive.ofMul (y.toMul ^ m) = Additive.ofMul 1
    exact congrArg Additive.ofMul (hpow y.toMul)
  have hchars : (Finset.univ : Finset (AddChar G ℂ)).card ≤ N := by
    rw [Finset.card_univ, AddChar.card_eq, Fintype.card_congr Additive.toMul, ←
      Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨Q, hQ, hQcard⟩ := Finset.exists_subset_card_eq hlarge
  have hlen : subgroupProductCap m N ≤ Q.toList.length := by rw [Finset.length_toList, hQcard]
  obtain ⟨U, hU₀, hU, hsum⟩ :=
    Combinatorics.AbelianZeroSum.exists_nonempty_labels_segment m N hm hmN hzero hchars Q.toList
      (Finset.nodup_toList Q) (fun p => Additive.ofMul (f p)) hlen
  have hUQ : U ⊆ Q := by
    intro p hp
    simpa only [Finset.toList_toFinset] using hU p hp
  have hUP := hUQ.trans hQ
  have hprod := Combinatorics.AbelianZeroSum.prod_one_of_add_sum_zero U f hsum
  let g := (Units.coeHom (ZMod L)).comp H.subtype
  refine ⟨U, hUP, hU₀, (Finset.card_le_card hUQ).trans_eq hQcard, ?_⟩
  calc
    _ = ∏ p ∈ U, g (f p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpP := (Finset.mem_erase.mp (hUP hp)).2
      simp only [f, dite_eq_left hpP, g, MonoidHom.comp_apply, Subgroup.subtype_apply,
        Units.coeHom_apply, ZMod.coe_unitOfCoprime]
    _ = g (∏ p ∈ U, f p) := (map_prod g f U).symm
    _ = 1 := by rw [hprod, map_one]

/-- Apply the subgroup product bound to labels with one image in a finite
quotient. Surjectivity gives the exact cardinality of the preimage subgroup,
while the supplied power annihilates every element of that subgroup. -/
theorem unitProd_one_of_common_image {L m : ℕ} [NeZero L] {A : Type*} [Group A] [Finite A]
    (χ : (ZMod L)ˣ →* A) (hχ : Function.Surjective χ) (v : A) (hm : 0 < m)
    (hmN : m ≤ Nat.card χ.ker * orderOf v) (hpow : ∀ u : (Subgroup.zpowers v).comap χ, u ^ m = 1)
    (P : Finset ℕ) (x : ℕ) (hcop : ∀ p ∈ P, p.Coprime L)
    (himage : ∀ p ∈ P, ∀ h : p.Coprime L, χ (ZMod.unitOfCoprime p h) = v)
    (hlarge : subgroupProductCap m (Nat.card χ.ker * orderOf v) ≤ (P.erase x).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase x ∧
        U.Nonempty ∧
        U.card ≤ subgroupProductCap m (Nat.card χ.ker * orderOf v) ∧
        (∏ p ∈ U, (p : ZMod L)) = 1 := by
  refine
    unitProd_one_of_subgroup_cap _ hm hmN hpow (card_preimage_cyclic χ hχ v).le P x hcop ?_ hlarge
  intro p hp h
  change χ (ZMod.unitOfCoprime p h) ∈ Subgroup.zpowers v
  rw [himage p hp h]
  exact Subgroup.mem_zpowers v

/-- Apply the subgroup product bound to labels of a common Legendre pattern
on selected odd factors, using the exact CRT preimage size as the group order. -/
theorem unitProd_one_of_legendre_pattern {L m : ℕ} [NeZero L] (S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hodd : ∀ p ∈ S, p ≠ 2) (v : S → ℤˣ) [Decidable (v = 1)] (hm : 0 < m)
    (hmN : m ≤ (L.totient / 2 ^ S.card) * (if v = 1 then 1 else 2))
    (hpow : ∀ u : (Subgroup.zpowers v).comap (primeFactorSignMap S hS), u ^ m = 1) (P : Finset ℕ)
    (x : ℕ) (hcop : ∀ p ∈ P, p.Coprime L)
    (himage :
      ∀ n ∈ P,
        ∀ p : S, @legendreSym p.val ⟨Nat.prime_of_mem_primeFactors (hS p.property)⟩ (n : ℤ) = v p)
    (hlarge :
      subgroupProductCap m ((L.totient / 2 ^ S.card) * (if v = 1 then 1 else 2)) ≤
        (P.erase x).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase x ∧
        U.Nonempty ∧
        U.card ≤ subgroupProductCap m ((L.totient / 2 ^ S.card) * (if v = 1 then 1 else 2)) ∧
        (∏ p ∈ U, (p : ZMod L)) = 1 := by
  refine
    unitProd_one_of_subgroup_cap _ hm hmN hpow (card_primeFactorSign_preimage S hS hodd v).le P x
      hcop ?_ hlarge
  intro n hn h
  change primeFactorSignMap S hS (ZMod.unitOfCoprime n h) ∈ Subgroup.zpowers v
  have he : primeFactorSignMap S hS (ZMod.unitOfCoprime n h) = v :=
    funext fun p ↦ Units.ext ((primeFactorSignMap_label S hS h p).trans (himage n hn p))
  rw [he]
  exact Subgroup.mem_zpowers v

/-- For progression labels, erasing the singleton exception leaves a
subgroup product of length at least two. This is the input for the
Korselt construction at the subgroup cap. -/
theorem progression_unitProd_subgroup {L m N : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ) (hm : 0 < m)
    (hmN : m ≤ N) (hpow : ∀ u : H, u ^ m = 1) (hcard : Nat.card H ≤ N) (P : Finset ℕ) (k : ℕ)
    (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L)
    (hmem : ∀ p ∈ P, ∀ h : p.Coprime L, ZMod.unitOfCoprime p h ∈ H)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hlarge : subgroupProductCap m N ≤ (P.erase (k * L + 1)).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase (k * L + 1) ∧
        2 ≤ U.card ∧ U.card ≤ subgroupProductCap m N ∧ (∏ p ∈ U, (p : ZMod L)) = 1 := by
  obtain ⟨U, hU, hUn, hcap, hres⟩ :=
    unitProd_one_of_subgroup_cap H hm hmN hpow hcard P (k * L + 1) hcop hmem hlarge
  refine ⟨U, hU, ?_, hcap, hres⟩
  by_contra hn
  have hU₁ : U.card = 1 := by
    have hp := Finset.card_pos.mpr hUn
    exact Nat.eq_of_le_of_lt_succ hp (Nat.lt_of_not_ge hn)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hU₁
  have hpU : p ∈ U := by
    rw [hp]; exact Finset.mem_singleton_self p
  obtain ⟨hpne, hpP⟩ := Finset.mem_erase.mp (hU hpU)
  obtain ⟨d, hd, hpform⟩ := hform p hpP
  rw [hp, Finset.prod_singleton] at hres
  have hunit : ZMod.unitOfCoprime p (hcop p hpP) = 1 := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, Units.val_one]
    exact hres
  exact hpne (eq_exception_of_unit_eq_one_of_progression hkL hd hpform (hcop p hpP) hunit)

/-- A common-signature class contained in a certified subgroup supplies
a Carmichael product passing all requested bases, with the number of
factors bounded by the subgroup segment length. -/
theorem carmichael_subset_of_subgroup {L m N : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ) (hm : 0 < m)
    (hmN : m ≤ N) (hpow : ∀ u : H, u ^ m = 1) (hcard : Nat.card H ≤ N) (W P : Finset ℕ) (k : ℕ)
    (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L)
    (hmem : ∀ p ∈ P, ∀ h : p.Coprime L, ZMod.unitOfCoprime p h ∈ H)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) (hprime : ∀ p ∈ P, p.Prime)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hlarge : subgroupProductCap m N ≤ (P.erase (k * L + 1)).card) :
    ∃ U : Finset ℕ,
      U ⊆ P.erase (k * L + 1) ∧
        2 ≤ U.card ∧
        U.card ≤ subgroupProductCap m N ∧
        Nat.IsCarmichael (∏ p ∈ U, p) ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  obtain ⟨U, hU, hU₂, hcap, hres⟩ :=
    progression_unitProd_subgroup H hm hmN hpow hcard P k hkL hcop hmem hform hlarge
  have hUP := hU.trans (Finset.erase_subset _ _)
  have hprimeU (p : ℕ) (hp : p ∈ U) := hprime p (hUP hp)
  obtain ⟨hcar, horder, hprod⟩ :=
    carmichael_primeProduct_of_progression L k hkL hprimeU hU₂ (fun p h => hform p (hUP h)) hres
  have hpass :=
    strongMillerRabinPass_all_of_signature_class (Q := U) (K := k * L) W hprimeU hU₂ horder hprod
      (fun p hp => hmod p (hUP hp)) hW (fun p hp => havoid p (hUP hp))
      (fun p hp q hq => hsign p (hUP hp) q (hUP hq))
  exact ⟨U, hU, hU₂, hcap, hcar, hpass⟩

/-- Compute the product threshold in the group generated by the surviving
candidates. The exponent is the least common multiple of their orders,
and the group order counts only the subgroup they generate. -/
theorem carmichael_subset_generated {L : ℕ} [NeZero L] (W P : Finset ℕ) (k : ℕ) (hkL : k.Coprime L)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hprime : ∀ p ∈ P, p.Prime) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    let A := P.erase (k * L + 1)
    let V := candidateUnits L A
    let H := Subgroup.closure (↑V : Set (ZMod L)ˣ)
    let K := subgroupProductCap (V.lcm orderOf) (Nat.card H)
    K ≤ A.card →
      ∃ U ⊆ A,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro A V H K hsize
  have hA : A ⊆ P := Finset.erase_subset _ _
  have he : Monoid.exponent H = V.lcm orderOf := exponent_closure_eq_lcm V
  have hAerase : A.erase (k * L + 1) = A := Finset.erase_idem
  have hK : subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤ (A.erase (k * L + 1)).card := by
    rw [he, hAerase]
    exact hsize
  have h :=
    carmichael_subset_of_subgroup H Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card) Monoid.pow_exponent_eq_one le_rfl W A
      k hkL (fun p hp ↦ hcop p (hA hp))
      (fun _ hp hc ↦ Subgroup.subset_closure (mem_candidateUnits hp hc))
      (fun p hp ↦ hform p (hA hp)) (fun p hp ↦ hprime p (hA hp)) (fun p hp ↦ hmod p (hA hp)) hW
      (fun p hp ↦ havoid p (hA hp)) (fun p hp q hq ↦ hsign p (hA hp) q (hA hq)) hK
  rw [he, hAerase] at h
  exact h

/-- When both candidate primes are three modulo four, reciprocity uses
the same sign factor for a fixed odd base. Agreement of the forward
symbols therefore implies agreement of the reversed symbols. -/
private theorem legendre_reverse_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr₂ : r ≠ 2) (hp₄ : p % 4 = 3) (hq₄ : q % 4 = 3)
    (h : @legendreSym p ⟨hp⟩ (r : ℤ) = @legendreSym q ⟨hq⟩ (r : ℤ)) :
    @legendreSym r ⟨hr⟩ (p : ℤ) = @legendreSym r ⟨hr⟩ (q : ℤ) := by
  have hp₂ : p ≠ 2 := fun he ↦ (by decide : (2 : ℕ) % 4 ≠ 3) (he ▸ hp₄)
  have hq₂ : q ≠ 2 := fun he ↦ (by decide : (2 : ℕ) % 4 ≠ 3) (he ▸ hq₄)
  rw [@legendreSym.quadratic_reciprocity' p r ⟨hp⟩ ⟨hr⟩ hp₂ hr₂,
    @legendreSym.quadratic_reciprocity' q r ⟨hq⟩ ⟨hr⟩ hq₂ hr₂, pow_mul, pow_mul,
    ZMod.neg_one_pow_div_two_of_three_mod_four hp₄, ZMod.neg_one_pow_div_two_of_three_mod_four hq₄,
    h]

/-- Use the reversed Legendre pattern of a reference candidate to choose
the preimage subgroup of the CRT sign map. All candidate primes agreeing
on the requested bases lie in this subgroup when its odd factors are
among those bases. Use its own exponent and order to bound the subset. -/
theorem carmichael_subset_of_legendre_CRT {L : ℕ} [NeZero L] (W P S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hSW : S ⊆ W) (hodd : ∀ r ∈ S, r ≠ 2) {p₀ : ℕ} (hp₀ : p₀ ∈ P) (k : ℕ)
    (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hprime : ∀ p ∈ P, p.Prime) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    let χ := primeFactorSignMap S hS
    let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ hp₀))
    let H := (Subgroup.zpowers v).comap χ
    let cap := subgroupProductCap (Monoid.exponent H) (Nat.card H)
    cap ≤ (P.erase (k * L + 1)).card →
      ∃ U : Finset ℕ,
        U ⊆ P.erase (k * L + 1) ∧
          2 ≤ U.card ∧
          U.card ≤ cap ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  dsimp only
  intro hlarge
  let χ := primeFactorSignMap S hS
  let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ hp₀))
  let H := (Subgroup.zpowers v).comap χ
  refine
    carmichael_subset_of_subgroup H Monoid.ExponentExists.of_finite.exponent_pos
      (Nat.le_of_dvd Nat.card_pos Group.exponent_dvd_nat_card) Monoid.pow_exponent_eq_one le_rfl W P
      k hkL hcop ?_ hform hprime hmod hW havoid hsign hlarge
  intro p hp h
  change χ (ZMod.unitOfCoprime p h) ∈ Subgroup.zpowers v
  have he : χ (ZMod.unitOfCoprime p h) = v := by
    funext r
    apply Units.ext
    rw [primeFactorSignMap_label, primeFactorSignMap_label]
    exact
      legendre_reverse_eq (hprime p hp) (hprime p₀ hp₀)
        (Nat.prime_of_mem_primeFactors (hS r.property)) (hodd r.val r.property) (hmod p hp)
        (hmod p₀ hp₀) (hsign p hp p₀ hp₀ r.val (hSW r.property) (hprime p hp) (hprime p₀ hp₀))
  rw [he]
  exact Subgroup.mem_zpowers v

/-- Odd CRT factors generated by the square classes of W give a common CRT pattern
without adding a signature split. Coprimality with L excludes all candidate primes
from the added coordinates, so the witness construction applies to the enlarged bases. -/
theorem carmichael_subset_of_square_class_CRT {L : ℕ} [NeZero L] (W P S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hgen : GeneratesSquareClasses W S) (hodd : ∀ r ∈ S, r ≠ 2) {p₀ : ℕ}
    (hp₀ : p₀ ∈ P) (k : ℕ) (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) (hprime : ∀ p ∈ P, p.Prime)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ)) :
    let χ := primeFactorSignMap S hS
    let v := χ (ZMod.unitOfCoprime p₀ (hcop p₀ hp₀))
    let H := (Subgroup.zpowers v).comap χ
    let cap := subgroupProductCap (Monoid.exponent H) (Nat.card H)
    cap ≤ (P.erase (k * L + 1)).card →
      ∃ U : Finset ℕ,
        U ⊆ P.erase (k * L + 1) ∧
          2 ≤ U.card ∧
          U.card ≤ cap ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  let B := W ∪ S
  have hWB : W ⊆ B := Finset.subset_union_left
  have hSB : S ⊆ B := Finset.subset_union_right
  have hBgen : GeneratesSquareClasses W B := by
    intro b hb
    rcases Finset.mem_union.mp hb with hw | hr
    · exact ⟨{b}, Finset.singleton_subset_iff.mpr hw, b, by rw [Finset.prod_singleton, id_eq]⟩
    · exact hgen b hr
  have hBpos (b) (hb : b ∈ B) : 0 < b :=
    (Finset.mem_union.mp hb).elim (hW b) (fun hr ↦ (Nat.prime_of_mem_primeFactors (hS hr)).pos)
  have hBavoid (p) (hp : p ∈ P) (b) (hb : b ∈ B) : ¬p ∣ b := by
    rcases Finset.mem_union.mp hb with hw | hr
    · exact havoid p hp b hw
    · exact fun h ↦
        (Nat.Prime.coprime_iff_not_dvd (hprime p hp)).mp (hcop p hp)
          (h.trans (Nat.dvd_of_mem_primeFactors (hS hr)))
  intro χ v H cap hcap
  obtain ⟨U, hU, htwo, hsize, hc, hpass⟩ :=
    carmichael_subset_of_legendre_CRT B P S hS hSB hodd hp₀ k hkL hcop hform hprime hmod hBpos
      hBavoid
      (fun p hp q hq b hb hp' hq' ↦
        legendre_eq_of_square_classes hp' hq' hWB hBgen (hBavoid p hp) (hBavoid q hq)
          (fun a ha ↦ hsign p hp q hq a ha hp' hq') b hb)
      hcap
  exact ⟨U, hU, htwo, hsize, hc, fun b hb ↦ hpass b (hWB hb)⟩

/-- Uniform CRT class cap before the common sign pattern is known. The class
subgroup has at most two kernel cosets and at most the full group order. Its
exponent is bounded by both the Carmichael exponent and this order bound. -/
noncomputable def crtSignatureCap (L h : ℕ) : ℕ :=
  let N := min L.totient (2 * (L.totient / 2 ^ h))
  subgroupProductCap (min (ArithmeticFunction.carmichael L) N) N

/-- A lower bound for the number of independent CRT coordinates gives an upper
bound for the uniform cap. Handle a zero order bound directly. -/
theorem crtSignatureCap_antitone (L : ℕ) : Antitone (crtSignatureCap L) := by
  intro h j hhj
  let N := fun i : ℕ ↦ min L.totient (2 * (L.totient / 2 ^ i))
  let m := fun i : ℕ ↦ min (ArithmeticFunction.carmichael L) (N i)
  have hN : N j ≤ N h := by
    exact
      min_le_min_left _
        (Nat.mul_le_mul_left _
          (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) hhj)
            (pow_pos (by decide : 0 < 2) _)))
  change subgroupProductCap (m j) (N j) ≤ subgroupProductCap (m h) (N h)
  by_cases hm : m j = 0
  · rw [hm]
    simp only [subgroupProductCap, Nat.cast_zero, zero_mul, Nat.floor_zero, add_zero, Nat.zero_le]
  · exact
      subgroupProductCap_mono (Nat.pos_of_ne_zero hm) (min_le_min_left _ hN) hN (min_le_right _ _)
        (min_le_right _ _)

/-- A subgroup with at most two cosets of a kernel of index `2 ^ h`
fits the uniform CRT class cap. Its exponent divides the ambient exponent
and its order bounds its own exponent. -/
theorem subgroup_cap_le_crt {L h : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ)
    (hk : Nat.card H ≤ 2 * (L.totient / 2 ^ h)) :
    subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤ crtSignatureCap L h := by
  have he : Monoid.exponent H ≤ ArithmeticFunction.carmichael L := by
    rw [ArithmeticFunction.carmichael_eq_exponent']
    exact
      Nat.le_of_dvd Monoid.ExponentExists.of_finite.exponent_pos
        (Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective)
  have hc := Nat.card_le_card_of_injective H.subtype H.subtype_injective
  rw [Nat.card_eq_fintype_card (α := (ZMod L)ˣ), ZMod.card_units_eq_totient] at hc
  have hN := le_min hc hk
  have hm := Nat.le_of_dvd (Nat.card_pos (α := H)) Group.exponent_dvd_nat_card
  exact
    subgroupProductCap_mono Monoid.ExponentExists.of_finite.exponent_pos (le_min he (hm.trans hN))
      hN hm (min_le_right _ _)

/-- The exact cap for every realized odd-factor sign pattern is bounded by the
same CRT cap. This permits choosing a signature class by pigeonhole afterwards. -/
theorem primeFactorSign_cap_le {L : ℕ} [NeZero L] (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hodd : ∀ r ∈ S, r ≠ 2) (v : S → ℤˣ) :
    let H := (Subgroup.zpowers v).comap (primeFactorSignMap S hS)
    subgroupProductCap (Monoid.exponent H) (Nat.card H) ≤ crtSignatureCap L S.card := by
  classical
  intro H
  have hk : Nat.card H ≤ 2 * (L.totient / 2 ^ S.card) := by
    rw [card_primeFactorSign_preimage S hS hodd v, Nat.mul_comm]
    apply Nat.mul_le_mul_right
    split_ifs <;> decide
  exact subgroup_cap_le_crt H hk

/-- From an unpartitioned candidate family, erase the exceptional prime and select
a realized signature class before applying the CRT subgroup bound. The supply condition
uses only the realized class count, the modulus, and the number of chosen odd factors. -/
theorem carmichael_subset_of_CRT_supply {L : ℕ} [NeZero L] (W P S : Finset ℕ)
    (hS : S ⊆ L.primeFactors) (hSW : S ⊆ W) (hodd : ∀ r ∈ S, r ≠ 2) (k : ℕ) (hkL : k.Coprime L)
    (hcop : ∀ p ∈ P, p.Coprime L) (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1)
    (hprime : ∀ p ∈ P, p.Prime) (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let Q := P.erase (k * L + 1)
    let K := crtSignatureCap L S.card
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
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hcard)
  have hVP := hv.trans hQP
  have hc :=
    carmichael_subset_of_legendre_CRT W V S hS hSW hodd hp₀ k hkL (fun p h ↦ hcop p (hVP h))
      (fun p h ↦ hform p (hVP h)) hp (fun p h ↦ hmod p (hVP h)) hW (fun p h ↦ havoid p (hVP h))
      hsign
  have he : V.erase (k * L + 1) = V :=
    Finset.erase_eq_of_notMem (fun h ↦ Finset.notMem_erase _ _ (hv h))
  dsimp only at hc
  rw [he] at hc
  have hcap :=
    primeFactorSign_cap_le S hS hodd
      (primeFactorSignMap S hS (ZMod.unitOfCoprime p₀ (hcop p₀ (hVP hp₀))))
  have hk : K ≤ V.card := (Nat.sub_le_iff_le_add.mp (le_refl (K - 1))).trans hcard
  obtain ⟨U, hu, hu₂, huK, hn, hpass⟩ := hc (hcap.trans hk)
  exact ⟨U, hu.trans hv, hu₂, huK.trans hcap, hn, hpass⟩

/-- Normalize a nonempty family of divisor labels before counting signatures or
selecting CRT factors. The exceptional candidate is k times the label lcm plus one,
and the CRT cap uses only the reduced modulus. -/
theorem carmichael_subset_of_normalized_CRT {L k : ℕ} (W P S : Finset ℕ) (d : ℕ → ℕ)
    (hP : P.Nonempty) (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (ha : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A S.card
    S ⊆ A.primeFactors →
      S ⊆ W →
      (∀ r ∈ S, r ≠ 2) →
      legendreSignatureCount W Q * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro M A Q K hS hSW hodd hsize
  obtain ⟨_, _, _, hsqA, hAL, hcopA, he, hlabels, _⟩ :=
    normalize_progression_divisors d hP hsq hk hkL hd hform
  let _ : NeZero A := ⟨hsqA.ne_zero⟩
  have h :=
    carmichael_subset_of_CRT_supply (L := A) W P S hS hSW hodd (k * P.gcd d) hcopA
      (fun p h ↦ (hcop p h).coprime_dvd_right hAL) (fun p h ↦ ⟨d p / P.gcd d, hlabels p h⟩) hp hm hW
      ha
  dsimp only at h
  change k * P.gcd d * A + 1 = k * M + 1 at he
  rw [he] at h
  exact h hsize

/-- Independent affine relations and the normalized CRT subgroup bound combine
in one finite supply test. For primes bounded by D the resulting Carmichael witness
is at most D to the normalized cap, and passes all requested bases. -/
theorem normalized_CRT_witness_of_relations {L k : ℕ} (W P S : Finset ℕ) (d : ℕ → ℕ) {r D : ℕ}
    (F : (W → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (hf : Function.Surjective F) (v : Fin r → ZMod 2)
    (hD : ∀ p ∈ P, p ≤ D) (hP : P.Nonempty) (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L)
    (hd : ∀ p ∈ P, d p ∣ L) (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L)
    (hp : ∀ p ∈ P, p.Prime) (hm : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b)
    (ha : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A S.card
    S ⊆ A.primeFactors →
      S ⊆ W →
      (∀ r ∈ S, r ≠ 2) →
      (∀ p ∈ Q, F (signatureVector W p) = v) →
      2 ^ (W.card - r) * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          (∏ p ∈ U, p) ≤ D ^ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro M A Q K hS hSW hodd hrel hsize
  have hcount := signatureCount_le_of_relations W Q F hf v hrel
  obtain ⟨U, hu, hu₂, huK, hn, hpass⟩ :=
    carmichael_subset_of_normalized_CRT W P S d hP hsq hk hkL hd hform hcop hp hm hW ha hS hSW hodd
      ((Nat.mul_le_mul_right _ hcount).trans_lt hsize)
  obtain ⟨p, hpP⟩ := hP
  have hD₁ : 1 ≤ D := (hp p hpP).pos.trans_le (hD p hpP)
  have hprod : (∏ p ∈ U, p) ≤ ∏ _p ∈ U, D :=
    Finset.prod_le_prod (fun p h ↦ hD p (Finset.mem_of_mem_erase (hu h)))
  rw [Finset.prod_const] at hprod
  exact ⟨U, hu, hu₂, huK, hprod.trans (Nat.pow_le_pow_right hD₁ huK), hn, hpass⟩

/-- The normalized CRT construction uses the exact number of realized variable-prime
signatures after erasing the normalized exceptional candidate. -/
theorem initial_subset_of_variable_CRT {L k B : ℕ} (P S : Finset ℕ) (d : ℕ → ℕ) (hP : P.Nonempty)
    (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hm : ∀ p ∈ P, p % 4 = 3) (ha : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A S.card
    S ⊆ A.primeFactors →
      S ⊆ Finset.Icc 1 B →
      (∀ r ∈ S, r ≠ 2) →
      legendreSignatureCount (variablePrimeSignatureBases B (k * P.gcd d)) Q * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ Finset.Icc 1 B,
            PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro M A Q K hS hSW hodd hsize
  have hQP : Q ⊆ P := Finset.erase_subset _ _
  obtain ⟨_, _, _, _, _, _, _, hlabels, _⟩ :=
    normalize_progression_divisors d hP hsq hk hkL hd hform
  have he :=
    signatureCount_eq_variable (B := B) (k := k * P.gcd d) Q (fun p h ↦ hp p (hQP h))
      (fun p h ↦ hm p (hQP h)) (fun p h ↦ ⟨_, (hlabels p (hQP h)).2⟩) (fun p h ↦ ha p (hQP h))
  apply
    carmichael_subset_of_normalized_CRT (Finset.Icc 1 B) P S d hP hsq hk hkL hd hform hcop hp hm
      (fun b h ↦ (Finset.mem_Icc.mp h).1) ha hS hSW hodd
  change legendreSignatureCount (Finset.Icc 1 B) Q * (K - 1) < Q.card
  rwa [he]

/-- For initial bases the normalized quotient fixes every odd prime coordinate
dividing k times the common gcd. Count only the remaining coordinates in the CRT
supply test, with the exceptional prime determined by the actual label lcm. -/
theorem initial_subset_of_normalized_CRT {L k B : ℕ} (P S : Finset ℕ) (d : ℕ → ℕ) (hP : P.Nonempty)
    (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hm : ∀ p ∈ P, p % 4 = 3) (ha : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A S.card
    S ⊆ A.primeFactors →
      S ⊆ Finset.Icc 1 B →
      (∀ r ∈ S, r ≠ 2) →
      2 ^ (variablePrimeSignatureBases B (k * P.gcd d)).card * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ Finset.Icc 1 B,
            PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro M A Q K hS hSW hodd hsize
  apply initial_subset_of_variable_CRT P S d hP hsq hk hkL hd hform hcop hp hm ha hS hSW hodd
  exact (Nat.mul_le_mul_right _ (legendreSignatureCount_le _ Q)).trans_lt hsize

/-- When all surviving primes have the same residue modulo eight, the normalized
initial-base CRT supply bound also omits the coordinate at two. -/
theorem initial_subset_of_CRT_mod_eight {L k B : ℕ} (P S : Finset ℕ) (d : ℕ → ℕ) (hP : P.Nonempty)
    (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) (hcop : ∀ p ∈ P, p.Coprime L) (hp : ∀ p ∈ P, p.Prime)
    (hm : ∀ p ∈ P, p % 4 = 3) (ha : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B, ¬p ∣ b) :
    let M := P.lcm d
    let A := M / P.gcd d
    let Q := P.erase (k * M + 1)
    let K := crtSignatureCap A S.card
    S ⊆ A.primeFactors →
      S ⊆ Finset.Icc 1 B →
      (∀ r ∈ S, r ≠ 2) →
      (∀ p ∈ Q, ∀ q ∈ Q, p % 8 = q % 8) →
      2 ^ ((variablePrimeSignatureBases B (k * P.gcd d)).erase 2).card * (K - 1) < Q.card →
      ∃ U ⊆ Q,
        2 ≤ U.card ∧
          U.card ≤ K ∧
          Nat.IsCarmichael (∏ p ∈ U, p) ∧
          ∀ b ∈ Finset.Icc 1 B,
            PrimeTest.StrongMillerRabinPass (∏ p ∈ U, p) (b : ZMod (∏ p ∈ U, p)) := by
  intro M A Q K hS hSW hodd h₈ hsize
  apply initial_subset_of_variable_CRT P S d hP hsq hk hkL hd hform hcop hp hm ha hS hSW hodd
  have hQP : Q ⊆ P := Finset.erase_subset _ _
  have ho (p) (h : p ∈ Q) : p ≠ 2 := fun eq ↦ (by decide : (2 : ℕ) % 4 ≠ 3) (eq ▸ hm p (hQP h))
  change legendreSignatureCount _ Q * (K - 1) < Q.card
  rw [signatureCount_erase_two (fun p h ↦ hp p (hQP h)) ho h₈]
  exact (Nat.mul_le_mul_right _ (legendreSignatureCount_le _ Q)).trans_lt hsize

/-- In one feasible signature class, first minimize the product of a full cap-sized
subset after removing the exceptional prime. The group argument then gives one witness
bounded by the product of every cap-sized subset of the remaining primes. -/
theorem carmichael_le_min_class_product {L m N : ℕ} [NeZero L] (H : Subgroup (ZMod L)ˣ) (hm : 0 < m)
    (hmN : m ≤ N) (hpow : ∀ u : H, u ^ m = 1) (hcard : Nat.card H ≤ N) (W P : Finset ℕ) (k : ℕ)
    (hkL : k.Coprime L) (hcop : ∀ p ∈ P, p.Coprime L)
    (hmem : ∀ p ∈ P, ∀ h : p.Coprime L, ZMod.unitOfCoprime p h ∈ H)
    (hform : ∀ p ∈ P, ∃ d, d ∣ L ∧ p = d * k + 1) (hprime : ∀ p ∈ P, p.Prime)
    (hmod : ∀ p ∈ P, p % 4 = 3) (hW : ∀ b ∈ W, 0 < b) (havoid : ∀ p ∈ P, ∀ b ∈ W, ¬p ∣ b)
    (hsign :
      ∀ p ∈ P,
        ∀ q ∈ P,
          ∀ b ∈ W,
            ∀ (hp : p.Prime) (hq : q.Prime),
              @legendreSym p ⟨hp⟩ (b : ℤ) = @legendreSym q ⟨hq⟩ (b : ℤ))
    (hlarge : subgroupProductCap m N ≤ (P.erase (k * L + 1)).card) :
    ∃ n : ℕ,
      Nat.IsCarmichael n ∧
        (∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) ∧
        ∀ V ⊆ P.erase (k * L + 1), V.card = subgroupProductCap m N → n ≤ ∏ p ∈ V, p := by
  let A := P.erase (k * L + 1)
  let S := A.powersetCard (subgroupProductCap m N)
  obtain ⟨V, hv, hmin⟩ :=
    Finset.exists_min_image S (fun V ↦ ∏ p ∈ V, p) (Finset.powersetCard_nonempty.mpr hlarge)
  obtain ⟨hVA, hVcard⟩ := Finset.mem_powersetCard.mp hv
  have hVP := hVA.trans (Finset.erase_subset _ _)
  have he : k * L + 1 ∉ V := fun ho ↦ Finset.notMem_erase _ _ (hVA ho)
  obtain ⟨U, hu, _, _, hc, hw⟩ :=
    carmichael_subset_of_subgroup H hm hmN hpow hcard W V k hkL (fun p ho ↦ hcop p (hVP ho))
      (fun p ho ↦ hmem p (hVP ho)) (fun p ho ↦ hform p (hVP ho)) (fun p ho ↦ hprime p (hVP ho))
      (fun p ho ↦ hmod p (hVP ho)) hW (fun p ho ↦ havoid p (hVP ho))
      (fun p ho q hq ↦ hsign p (hVP ho) q (hVP hq)) (by rw [Finset.erase_eq_of_notMem he, hVcard])
  refine ⟨_, hc, hw, ?_⟩
  intro B hB hsize
  exact
    (Finset.prod_le_prod_of_subset_of_one_le (hu.trans (Finset.erase_subset _ _))
          (fun p ho _ ↦ (hprime p (hVP ho)).pos)).trans
      (hmin B (Finset.mem_powersetCard.mpr ⟨hB, hsize⟩))

/-- In a finite partition, some class retains its own positive threshold after
discarding class-specific forbidden elements if the total count exceeds the sum of
the thresholds minus one and the actual collisions in each class. -/
theorem exists_feasible_signature_class {ι : Type*} [DecidableEq ι] (P : Finset ℕ) (C : Finset ι)
    (label : ℕ → ι) (K : ι → ℕ) (F : ι → Finset ℕ) (hm : ∀ p ∈ P, label p ∈ C)
    (h : (∑ c ∈ C, (K c - 1 + ((P.filter (fun p ↦ label p = c)) ∩ F c).card)) < P.card) :
    ∃ c ∈ C, K c ≤ ((P.filter (fun p ↦ label p = c)) \ F c).card := by
  by_contra! hn
  apply (not_le_of_gt h)
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_le_sum
  intro c hc
  have he := Finset.card_sdiff_add_card_inter (P.filter (fun p ↦ label p = c)) (F c)
  have hb := hn c hc
  exact he.symm.trans_le (Nat.add_le_add_right (Nat.le_pred_of_lt hb) _)

/-- For a nonempty finite family of feasible classes with possibly different caps,
one witness is bounded by every admissible cap-sized product in every class. -/
theorem bounded_bases_of_feasible_classes {ι : Type*} {W : Finset ℕ} (C : Finset ι)
    (hc : C.Nonempty) (Q : ι → Finset ℕ) (K : ι → ℕ) (hsize : ∀ c ∈ C, K c ≤ (Q c).card)
    (hw :
      ∀ c ∈ C,
        ∃ n : ℕ,
          Nat.IsCarmichael n ∧
            (∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) ∧
            ∀ V ⊆ Q c, V.card = K c → n ≤ ∏ p ∈ V, p) :
    ∃ n : ℕ,
      Nat.IsCarmichael n ∧
        (∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) ∧
        ∀ c ∈ C, ∀ V ⊆ Q c, V.card = K c → n ≤ ∏ p ∈ V, p := by
  let S := C.sigma (fun c ↦ (Q c).powersetCard (K c))
  obtain ⟨c, hmem⟩ := hc
  obtain ⟨V, hv⟩ := Finset.powersetCard_nonempty.mpr (hsize c hmem)
  have hs : S.Nonempty := ⟨⟨c, V⟩, Finset.mem_sigma.mpr ⟨hmem, hv⟩⟩
  obtain ⟨⟨j, A⟩, hjA, hmin⟩ := Finset.exists_min_image S (fun i ↦ ∏ p ∈ i.2, p) hs
  obtain ⟨hj, ha⟩ := Finset.mem_sigma.mp hjA
  obtain ⟨n, hcar, hpass, hbound⟩ := hw j hj
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ha
  refine ⟨n, hcar, hpass, ?_⟩
  intro i hi B hB hk
  exact
    (hbound A hsub hcard).trans
      (hmin ⟨i, B⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_powersetCard.mpr ⟨hB, hk⟩⟩))

end PseudoPrime.PrimeTest.MillerRabin.AGP
