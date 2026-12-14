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

/-- Five candidates colored by at most four signatures contain a distinct
same-color pair. This lets a prime-supply block contribute both endpoints. -/
theorem exists_same_color_pair {α : Type*} (S : Finset α) (color : α → Fin 4) (hS : 5 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ color a = color b := by
  apply
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.univ) ?_
      (fun _ _ ↦ Finset.mem_univ _)
  exact (show (Finset.univ : Finset (Fin 4)).card < 5 from by decide).trans_le hS

/-- A family of monochromatic pairs has a signature class containing at least
a quarter of its pairs. Restrict the index set so that both endpoints survive. -/
theorem exists_large_pair_color {ι α : Type*} (I : Finset ι) (endpoint : ι × Bool → α)
    (color : α → Fin 4)
    (hpair : ∀ i ∈ I, color (endpoint (i, false)) = color (endpoint (i, true))) :
    ∃ c : Fin 4,
      ∃ J ⊆ I, I.card ≤ 4 * J.card ∧ ∀ i ∈ J, ∀ b : Bool, color (endpoint (i, b)) = c := by
  let f (i : ι) := color (endpoint (i, false))
  let fiber (c : Fin 4) := I.filter (fun i ↦ f i = c)
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_max_image Finset.univ (fun c ↦ (fiber c).card) ⟨0, Finset.mem_univ _⟩
  refine ⟨c, fiber c, Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      I.card = ∑ x : Fin 4, (fiber x).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _ : Fin 4, (fiber c).card := Finset.sum_le_sum hc
      _ = 4 * (fiber c).card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  · intro i hi b
    have h := Finset.mem_filter.mp hi
    cases b
    · exact h.2
    · exact (hpair i h.1).symm.trans h.2

/-- If a bad predicate holds on at most one endpoint of every complete
pair, at most half the endpoints in any disjoint subfamily are bad.
Projection onto pair indices is injective on the bad tagged endpoints. -/
theorem bad_endpoints_at_most_half {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (endpoint : ι × Bool → α) (bad : α → Prop) [DecidablePred bad]
    (hinj :
      ((I ×ˢ (Finset.univ : Finset Bool) : Finset (ι × Bool)) : Set (ι × Bool)).InjOn endpoint)
    (hbad : ∀ i ∈ I, ¬(bad (endpoint (i, false)) ∧ bad (endpoint (i, true)))) :
    2 * (((I ×ˢ Finset.univ).image endpoint).filter bad).card ≤
      ((I ×ˢ Finset.univ).image endpoint).card := by
  have hcard :
    (((I ×ˢ Finset.univ).filter (fun x ↦ bad (endpoint x))).image endpoint).card ≤ I.card := by
    refine Finset.card_image_le.trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)
    · exact fun _ hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    · rintro ⟨i, b⟩ hx ⟨j, c⟩ hy h
      change i = j at h
      subst j
      have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      have hb := (Finset.mem_filter.mp hx).2
      have hc := (Finset.mem_filter.mp hy).2
      cases b <;> cases c
      · rfl
      · exact (hbad i hi ⟨hb, hc⟩).elim
      · exact (hbad i hi ⟨hc, hb⟩).elim
      · rfl
  rw [Finset.filter_image, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    Fintype.card_bool, Nat.mul_comm I.card]
  exact Nat.mul_le_mul_left 2 hcard

/-- From disjoint blocks of five or more candidates, choose a disjoint
monochromatic pair per block and retain a common color class of pairs.
Every pair in the retained blocks inherits the supplied pairwise condition. -/
theorem select_monochromatic_pairs {ι α : Type*} (I : Finset ι) (block : ι → Finset α)
    (color : α → Fin 4) (good : α → α → Prop) (hsize : ∀ i ∈ I, 5 ≤ (block i).card)
    (hdisj : (↑I : Set ι).PairwiseDisjoint block)
    (hgood : ∀ i ∈ I, ∀ a ∈ block i, ∀ b ∈ block i, a ≠ b → good a b) :
    ∃ (J : Finset { i // i ∈ I }) (endpoint : { i // i ∈ I } × Bool → α) (c : Fin 4),
      I.card ≤ 4 * J.card ∧
        ((J ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _).InjOn endpoint ∧
        (∀ i ∈ J, ∀ b, endpoint (i, b) ∈ block i.val ∧ color (endpoint (i, b)) = c) ∧
        ∀ i ∈ J, good (endpoint (i, false)) (endpoint (i, true)) := by
  classical
  have pick (i : { i // i ∈ I }) :
    ∃ z : α × α, z.1 ∈ block i ∧ z.2 ∈ block i ∧ z.1 ≠ z.2 ∧ color z.1 = color z.2 := by
    obtain ⟨a, ha, b, hb, hne, he⟩ := exists_same_color_pair (block i) color (hsize i i.property)
    exact ⟨(a, b), ha, hb, hne, he⟩
  let pair (i : { i // i ∈ I }) := Classical.choose (pick i)
  let endpoint (x : { i // i ∈ I } × Bool) := if x.2 then (pair x.1).2 else (pair x.1).1
  have hmem (i : { i // i ∈ I }) (b : Bool) : endpoint (i, b) ∈ block i := by
    cases b
    · exact (Classical.choose_spec (pick i)).1
    · exact (Classical.choose_spec (pick i)).2.1
  have hinj : Function.Injective endpoint := by
    rintro ⟨i, b⟩ ⟨j, d⟩ he
    have hij : i = j := by
      by_contra hne
      exact
        Finset.disjoint_left.mp (hdisj i.property j.property (fun h ↦ hne (Subtype.ext h)))
          (hmem i b) (he ▸ hmem j d)
    subst j
    have hne := (Classical.choose_spec (pick i)).2.2.1
    cases b <;> cases d
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  obtain ⟨c, J, _, hJ, hc⟩ :=
    exists_large_pair_color I.attach endpoint color
      (fun i _ ↦ (Classical.choose_spec (pick i)).2.2.2)
  rw [Finset.card_attach] at hJ
  exact
    ⟨J, endpoint, c, hJ, hinj.injOn, fun i hi b ↦ ⟨hmem i b, hc i hi b⟩, fun i _ ↦
      hgood i i.property _ (hmem i false) _ (hmem i true) (Classical.choose_spec (pick i)).2.2.1⟩

/-- On nonzero quadratic signs, agreement of the positive-sign bit
implies equality of the signs. -/
private theorem sign_eq_of_bit_eq {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : (if x = 1 then (1 : Fin 2) else 0) = (if y = 1 then 1 else 0)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact False.elim ((by decide : ¬(1 : Fin 2) = 0) h)
  · exact False.elim ((by decide : ¬(0 : Fin 2) = 1) h)
  · rfl

/-- Progression primes above `B` admit four colors that determine all
prime-base signs through `B`. An odd base other than the exception divides
the common quotient, so reciprocity fixes its sign. The exceptional
coordinate contributes only when it is a prime in the range. -/
theorem exists_larsen_prime_color {B k e : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hB : ∀ p ∈ P, B < p) (hm : ∀ p ∈ P, p % 4 = 3) (hf : ∀ p ∈ P, ∃ d, p = d * k + 1)
    (hd : ∀ ℓ ∈ Nat.primesLE B, ℓ ≠ 2 → ℓ ≠ e → ℓ ∣ k) :
    ∃ color : ℕ → Fin 4,
      ∀ p (hpP : p ∈ P) q (hqP : q ∈ P),
        color p = color q →
          ∀ ℓ ∈ Nat.primesLE B,
            @legendreSym p ⟨hp p hpP⟩ (ℓ : ℤ) = @legendreSym q ⟨hp q hqP⟩ (ℓ : ℤ) := by
  let bit (p ℓ : ℕ) : Fin 2 :=
    if h : p.Prime then if ℓ ∈ Nat.primesLE B ∧ @legendreSym p ⟨h⟩ (ℓ : ℤ) = 1 then 1 else 0 else 0
  refine ⟨fun p ↦ finProdFinEquiv (bit p 2, bit p e), ?_⟩
  intro p hpP q hqP hc ℓ hℓ
  have hcoord (hb : bit p ℓ = bit q ℓ) :
    @legendreSym p ⟨hp p hpP⟩ (ℓ : ℤ) = @legendreSym q ⟨hp q hqP⟩ (ℓ : ℤ) := by
    have hℓB := (Nat.mem_primesLE.mp hℓ).1
    have hpz : ((ℓ : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      exact
        mt (ZMod.natCast_eq_zero_iff ℓ p).mp
          (Nat.not_dvd_of_pos_of_lt (Nat.prime_of_mem_primesLE hℓ).pos (hℓB.trans_lt (hB p hpP)))
    have hqz : ((ℓ : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast]
      exact
        mt (ZMod.natCast_eq_zero_iff ℓ q).mp
          (Nat.not_dvd_of_pos_of_lt (Nat.prime_of_mem_primesLE hℓ).pos (hℓB.trans_lt (hB q hqP)))
    apply
      sign_eq_of_bit_eq (@legendreSym.eq_one_or_neg_one p ⟨hp p hpP⟩ _ hpz)
        (@legendreSym.eq_one_or_neg_one q ⟨hp q hqP⟩ _ hqz)
    simpa only [bit, dite_eq_left (hp p hpP), dite_eq_left (hp q hqP), hℓ, true_and] using hb
  by_cases h₂ : ℓ = 2
  · exact hcoord (h₂ ▸ congrArg Prod.fst (finProdFinEquiv.injective hc))
  by_cases he : ℓ = e
  · exact hcoord (he ▸ congrArg Prod.snd (finProdFinEquiv.injective hc))
  obtain ⟨d, hdp⟩ := hf p hpP
  obtain ⟨f, hfq⟩ := hf q hqP
  have hL := Nat.prime_of_mem_primesLE hℓ
  have hD := hd ℓ hℓ h₂ he
  exact
    (legendre_fixed_of_dvd_quotient (hp p hpP) hL h₂ (hm p hpP) hD hdp).trans
      (legendre_fixed_of_dvd_quotient (hp q hqP) hL h₂ (hm q hqP) hD hfq).symm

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
  signs :
    ∀ p ∈ S,
      ∀ q ∈ S,
        ∀ ℓ ∈ Nat.primesLE B,
          ∀ (hp : p.Prime) (hq : q.Prime), @legendreSym p ⟨hp⟩ (ℓ : ℤ) = @legendreSym q ⟨hq⟩ (ℓ : ℤ)

/-- A certified progression product is Carmichael and passes every positive
integer base through `B`. Coprimality supplies the common exponent, and
prime-base sign agreement extends to all the required bases. -/
theorem passes_of_shortProductCert {D k B : ℕ} {S : Finset ℕ} (hcop : Nat.Coprime k D)
    (h : ShortProductCert D k B S) :
    let n := ∏ p ∈ S, p
    Nat.IsCarmichael n ∧ ∀ a : ℕ, 0 < a → a ≤ B → StrongMillerRabinPass n (a : ZMod n) := by
  obtain ⟨hc, ho, hm⟩ :=
    carmichael_primeProduct_of_progression D k hcop h.prime h.card_ge h.progression h.product_mod
  refine ⟨hc, fun a ha haB ↦ ?_⟩
  have hn (p : ℕ) (hp : p ∈ S) : ¬p ∣ a := fun hd ↦
    (haB.trans_lt (h.base_lt p hp)).not_ge (Nat.le_of_dvd ha hd)
  exact
    strongMillerRabinPass_all_of_signature_class {a} h.prime h.card_ge ho hm h.mod_four
      (fun _ hb ↦ (Finset.mem_singleton.mp hb).symm ▸ ha)
      (fun p hp _ hb ↦ (Finset.mem_singleton.mp hb).symm ▸ hn p hp)
      (fun p hp q hq b hb pp qp ↦
        Finset.mem_singleton.mp hb ▸
          legendre_eq_of_prime_bases pp qp (fun ℓ hℓ ↦ h.signs p hp q hq ℓ hℓ pp qp) ha haB)
      a (Finset.mem_singleton_self a)

/-- Distinct finite sets of primes have distinct products. Prime divisibility
recovers membership, so families of certificates can be counted by their products. -/
theorem prime_finset_prod_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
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
    ∃ R : Finset ℕ,
      R.card = F.card ∧
        ∀ n ∈ R,
          X < (n : ℝ) ∧
            (n : ℝ) < U ∧
            Nat.IsCarmichael n ∧ ∀ a : ℕ, 0 < a → a ≤ B → StrongMillerRabinPass n (a : ZMod n) := by
  let prod (S : Finset ℕ) := ∏ p ∈ S, p
  refine
    ⟨F.image prod,
      Finset.card_image_of_injOn
        (fun S hS T hT h ↦ prime_finset_prod_injective (hcert S hS).prime (hcert T hT).prime h),
      ?_⟩
  intro n hn
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  exact ⟨(hwindow S hS).1, (hwindow S hS).2, passes_of_shortProductCert hcop (hcert S hS)⟩

/-- Overlapping consecutive parameter windows cover every point above the
first left endpoint once their right endpoints are cofinal. -/
theorem mem_overlapping_windows (lower upper : ℕ → ℝ) {X : ℝ} (hX : lower 0 ≤ X)
    (hoverlap : ∀ n, lower (n + 1) ≤ upper n) (hcofinal : ∀ x, ∃ n, x ≤ upper n) :
    ∃ n, X ∈ Set.Icc (lower n) (upper n) := by
  obtain ⟨n, hn⟩ := hcofinal X
  induction n with
  | zero => exact ⟨0, hX, hn⟩
  | succ n ih =>
    rcases le_or_gt X (upper n) with hu | hu
    · exact ih hu
    · exact ⟨n + 1, (hoverlap n).trans hu.le, hn⟩

/-- Uniform local prime-product certificates on overlapping parameter windows
give the same Carmichael count and Miller–Rabin cutoff for each real target
above the first window. The modulus and prime sets may depend on the target. -/
theorem short_interval_products_of_cover (lower upper : ℕ → ℝ) (right : ℝ → ℝ)
    (count cutoff : ℝ → ℕ) (hoverlap : ∀ n, lower (n + 1) ≤ upper n)
    (hcofinal : ∀ x, ∃ n, x ≤ upper n)
    (hlocal :
      ∀ n X,
        X ∈ Set.Icc (lower n) (upper n) →
          ∃ D k : ℕ,
            Nat.Coprime k D ∧
              ∃ F : Finset (Finset ℕ),
                count X ≤ F.card ∧
                  (∀ S ∈ F, ShortProductCert D k (cutoff X) S) ∧
                  ∀ S ∈ F, X < ((∏ p ∈ S, p : ℕ) : ℝ) ∧ ((∏ p ∈ S, p : ℕ) : ℝ) < right X) :
    ∀ X,
      lower 0 ≤ X →
        ∃ R : Finset ℕ,
          count X ≤ R.card ∧
            ∀ n ∈ R,
              X < (n : ℝ) ∧
                (n : ℝ) < right X ∧
                Nat.IsCarmichael n ∧
                ∀ a : ℕ, 0 < a → a ≤ cutoff X → StrongMillerRabinPass n (a : ZMod n) := by
  intro X hX
  obtain ⟨n, hn⟩ := mem_overlapping_windows lower upper hX hoverlap hcofinal
  obtain ⟨D, k, hcop, F, hcard, hcert, hwindow⟩ := hlocal n X hn
  obtain ⟨R, hR, hvalues⟩ := short_interval_products hcop F hcert hwindow
  exact ⟨R, hR.symm ▸ hcard, hvalues⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
