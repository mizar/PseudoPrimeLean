/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Defs
public import Mathlib.Algebra.BigOperators.ModEq
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LocalLegendreCriterion
public import PseudoPrime.NumberTheory.PrimeProducts

/-! # Carmichael numbers from finite prime products

This file records the Korselt criterion for products of distinct primes whose
predecessors divide one common modulus.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/--
Inputs: `S` is a finite set of distinct natural primes, each `p - 1` divides
`K`, and `K` divides the product of the primes minus one.

Claim: the product of `S` is a Carmichael number, provided `S` has at least two
members.

Content: pairwise distinct primes make the product squarefree and nonprime;
the common divisibility conditions give Korselt's divisibility criterion.

Proof: establish squarefreeness from pairwise coprimality, use two distinct
factors for size and nonprimality, then apply `Nat.isCarmichael_iff_korselt`.

Role: this is the Carmichael-number part of the AGP finite subset-product
construction; the subset theorem must supply `S`, `K`, and the congruence.
-/
theorem isCarmichael_finset_prime_product {S : Finset ℕ} {K : ℕ} (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : 2 ≤ S.card) (horder : ∀ p ∈ S, p - 1 ∣ K) (hproductMod : K ∣ (∏ p ∈ S, p) - 1) :
    Nat.IsCarmichael (∏ p ∈ S, p) := by
  let a : ℕ := ∏ p ∈ S, p
  have hpair : Set.Pairwise (S : Set ℕ) (Function.onFun IsRelPrime fun p : ℕ => p) := by
    intro p hp q hq hpq
    exact (Nat.coprime_iff_isRelPrime).mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).2 hpq)
  have hsq : Squarefree a := by
    dsimp only [a]
    apply Finset.squarefree_prod_of_pairwise_isCoprime hpair
    intro p hp
    exact (hprime p hp).squarefree
  have htwo : ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
    apply Finset.one_lt_card.mp
    exact lt_of_lt_of_le (by decide : 1 < 2) hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := htwo
  have hprodPQ : p * q ≤ a := by
    dsimp only [a]
    calc
      p * q = ∏ r ∈ ({p, q} : Finset ℕ), r := by
        rw [Finset.prod_insert (Finset.notMem_singleton.mpr hpq), Finset.prod_singleton]
      _ ≤ ∏ r ∈ S, r :=
        Finset.prod_le_prod_of_subset_of_one_le
          (by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hr | hr
            · rw [hr]
              exact hp
            · rw [hr]
              exact hq)
          (by
            intro r hr hrnot
            exact Nat.le_trans (by decide : 1 ≤ 2) ((hprime r hr).two_le))
  have htwoa : 2 < a := by
    dsimp only [a] at hprodPQ ⊢
    exact
      lt_of_lt_of_le
        (lt_of_lt_of_le (by decide : 2 < 2 * 2)
          (Nat.mul_le_mul (Nat.Prime.two_le (hprime p hp)) (Nat.Prime.two_le (hprime q hq))))
        hprodPQ
  have hnotprime : ¬Nat.Prime a := by
    intro ha
    have hpdiv : p ∣ a := by
      refine ⟨(∏ r ∈ S.erase p, r), ?_⟩
      dsimp only [a]
      calc
        ∏ r ∈ S, r = (∏ r ∈ S.erase p, r) * p := (Finset.prod_erase_mul S (fun r : ℕ => r) hp).symm
        _ = p * (∏ r ∈ S.erase p, r) := Nat.mul_comm _ _
    have hqdiv : q ∣ a := by
      refine ⟨(∏ r ∈ S.erase q, r), ?_⟩
      dsimp only [a]
      calc
        ∏ r ∈ S, r = (∏ r ∈ S.erase q, r) * q := (Finset.prod_erase_mul S (fun r : ℕ => r) hq).symm
        _ = q * (∏ r ∈ S.erase q, r) := Nat.mul_comm _ _
    have hpa := ha.eq_one_or_self_of_dvd p hpdiv
    have hqa := ha.eq_one_or_self_of_dvd q hqdiv
    have hpne : p ≠ 1 := Nat.ne_of_gt (Nat.Prime.one_lt (hprime p hp))
    have hqne : q ≠ 1 := Nat.ne_of_gt (Nat.Prime.one_lt (hprime q hq))
    rcases hpa with hpa | hpa
    · exact hpne hpa
    · rcases hqa with hqa | hqa
      · exact hqne hqa
      · exact hpq (hpa.trans hqa.symm)
  apply (Nat.isCarmichael_iff_korselt).2
  refine ⟨htwoa, hnotprime, hsq, ?_⟩
  intro r hr hrdvd
  have hrprime : Prime r := (Nat.prime_iff).mp hr
  have hrdvdprod : r ∣ ∏ p ∈ S, p := by simpa only [a] using hrdvd
  obtain ⟨p, hp, hpr⟩ := (Prime.dvd_finsetProd_iff hrprime (fun p : ℕ => p)).mp hrdvdprod
  have hpeq : p = r := by
    rcases (hprime p hp).eq_one_or_self_of_dvd r hpr with h | h
    · exact False.elim ((Nat.ne_of_gt (Nat.Prime.one_lt hr)) h)
    · exact h.symm
  rw [← hpeq]
  exact dvd_trans (horder p hp) hproductMod

/-- If a Carmichael number is divisible by the current prefix, that prefix
must be coprime to the lcm of the predecessors of any already known factors.
Korselt's criterion puts this lcm into the predecessor of the full number. -/
theorem carmichael_prefix_coprime {A n : ℕ} (hc : Nat.IsCarmichael n) (hA : A ∣ n) (P : Finset ℕ)
    (hP : P ⊆ n.primeFactors) : A.Coprime (P.lcm (fun p ↦ p - 1)) := by
  obtain ⟨hsize, _, _, hk⟩ := Nat.isCarmichael_iff_korselt.mp hc
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans hsize.le
  have hlcm : P.lcm (fun p ↦ p - 1) ∣ n - 1 :=
    Finset.lcm_dvd
      (fun p hp ↦
        hk p (Nat.prime_of_mem_primeFactors (hP hp)) (Nat.dvd_of_mem_primeFactors (hP hp)))
  have hcop : n.Coprime (n - 1) := (Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right _)
  exact (hcop.coprime_dvd_right hlcm).coprime_dvd_left hA

/-- In a Carmichael number completed by a last prime `q`, the predecessor
of `q` divides the predecessor of the product of the other factors. -/
theorem carmichael_last_prime_dvd {A q : ℕ} (hc : Nat.IsCarmichael (A * q)) (hq : q.Prime) :
    q - 1 ∣ A - 1 := by
  obtain ⟨hsize, _, _, hk⟩ := Nat.isCarmichael_iff_korselt.mp hc
  have hn : 1 ≤ A * q := (by decide : 1 ≤ 2).trans hsize.le
  have hqMod := Nat.modEq_of_dvd' hq.one_lt.le (dvd_refl (q - 1))
  have hmul := hqMod.mul_left A
  rw [mul_one] at hmul
  have hlast := Nat.modEq_of_dvd' hn (hk q hq (dvd_mul_left q A))
  exact (hlast.trans hmul.symm).dvd'

/-- Enumerate divisors using the smaller entry of each divisor pair. -/
def pairedDivisors (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅
  else
    let S := (Finset.Icc 1 n.sqrt).filter (fun d ↦ d ∣ n)
    S ∪ S.image (fun d ↦ n / d)

/-- The smaller divisor and its quotient account for every positive divisor.
Zero has the same empty enumeration as `Nat.divisors`. -/
theorem pairedDivisors_eq (n : ℕ) : pairedDivisors n = n.divisors := by
  by_cases hn : n = 0
  · subst n
    rw [pairedDivisors, ite_eq_left rfl, Nat.divisors_zero]
  rw [pairedDivisors, ite_eq_right hn]
  ext d
  rw [Finset.mem_union, Nat.mem_divisors]
  constructor
  · rintro (hd | hd)
    · exact ⟨(Finset.mem_filter.mp hd).2, hn⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨Nat.div_dvd_of_dvd (Finset.mem_filter.mp ha).2, hn⟩
  · rintro ⟨hd, _⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    by_cases hsmall : d ≤ n.sqrt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hsmall⟩, hd⟩)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hd
    have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hd0
    have hq : n / d ≤ n.sqrt := by
      by_contra! h
      exact
        (not_lt_of_ge
            ((Nat.mul_le_mul (Nat.succ_le_of_lt h)
                  (Nat.succ_le_of_lt (lt_of_not_ge hsmall))).trans_eq
              hmul))
          (Nat.lt_succ_sqrt n)
    exact
      Or.inr
        (Finset.mem_image.mpr
          ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq0, hq⟩, Nat.div_dvd_of_dvd hd⟩,
            Nat.div_eq_of_eq_mul_left hq0 (hmul.symm.trans (mul_comm _ _))⟩)

/-- Complete a known prime prefix by a larger prime. Enumerate divisors of
the predecessor of the prefix product, and retain the completions meeting
the size bound and the congruence at the lcm of the prefix predecessors. -/
def carmichaelCompletions (P : Finset ℕ) (B : ℕ) : Finset ℕ :=
  let A := ∏ p ∈ P, p
  let M := P.lcm (fun p ↦ p - 1)
  ((pairedDivisors (A - 1)).filter fun d ↦
        A * (d + 1) ≤ B ∧ M ∣ A * (d + 1) - 1 ∧ (∀ p ∈ P, p < d + 1) ∧ (d + 1).Prime).image
    (fun d ↦ A * (d + 1))

/-- Removing the largest prime factor of any bounded Carmichael number
leaves a prefix whose completion list contains that number. -/
theorem carmichael_mem_completions {n B : ℕ} (hc : Nat.IsCarmichael n) (hB : n ≤ B) :
    let hP := Nat.nonempty_primeFactors.mpr (lt_trans (by decide : 1 < 2) hc.two_lt)
    n ∈ carmichaelCompletions (n.primeFactors.erase (n.primeFactors.max' hP)) B := by
  intro hP
  let q := n.primeFactors.max' hP
  let P := n.primeFactors.erase q
  let A := ∏ p ∈ P, p
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hprime.pos
  have hn : A * q = n :=
    (Finset.prod_erase_mul _ (fun p ↦ p) hq).trans
      (Nat.prod_primeFactors_of_squarefree hc.squarefree)
  have hA0 : A ≠ 0 := fun h ↦
    (lt_trans (by decide : 0 < 2) hc.two_lt).ne' (by rw [← hn, h, zero_mul])
  have hA1 : A ≠ 1 := fun h ↦ hc.not_prime (by rwa [← hn, h, one_mul])
  have hA : A - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hA0) (Ne.symm hA1))
  have hlast := carmichael_last_prime_dvd (hn.symm ▸ hc) hprime
  have hlcm : P.lcm (fun p ↦ p - 1) ∣ n - 1 :=
    Finset.lcm_dvd fun p hp ↦
      hc.prime_sub_one_dvd (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
  have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
  apply Finset.mem_image.mpr
  refine ⟨q - 1, ?_, (congrArg (A * ·) hqeq).trans hn⟩
  apply Finset.mem_filter.mpr
  refine
    ⟨by
      rw [pairedDivisors_eq]; exact Nat.mem_divisors.mpr ⟨hlast, hA⟩, ?_⟩
  rw [hqeq, hn]
  exact
    ⟨hB, hlcm, fun p hp ↦
      lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1,
      hprime⟩

/-- Above a coprime prefix product, the final-prime congruence fixes the
last prime's residue to the inverse of the prefix product modulo the lcm. -/
theorem carmichael_completion_modEq {A M q : ℕ} [NeZero M] (hcop : A.Coprime M) (hA : 0 < A)
    (hq : 0 < q) : M ∣ A * q - 1 ↔ q ≡ ((A : ZMod M)⁻¹).val [MOD M] := by
  let u := ZMod.unitOfCoprime A hcop
  let v : ZMod M := (u⁻¹ : (ZMod M)ˣ)
  have hval : (((A : ZMod M)⁻¹).val : ZMod M) = v := ZMod.natCast_zmod_val _
  have hmul : (u : ZMod M) * v = 1 := ZMod.coe_mul_inv_eq_one A hcop
  rw [← Nat.modEq_iff_dvd' (Nat.mul_pos hA hq)]
  constructor
  · intro h
    have hh := (ZMod.natCast_eq_natCast_iff 1 (A * q) M).mpr h
    rw [Nat.cast_one, Nat.cast_mul] at hh
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [hval]
    calc
      (q : ZMod M) = v * ((u : ZMod M) * (q : ZMod M)) := by
        rw [← mul_assoc, mul_comm v, hmul, one_mul]
      _ = v := by rw [ZMod.coe_unitOfCoprime, ← hh, mul_one]
  · intro h
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    rw [hval] at hh
    apply (ZMod.natCast_eq_natCast_iff 1 (A * q) M).mp
    rw [Nat.cast_one, Nat.cast_mul, hh]
    exact hmul.symm

/-- Compute the least nonnegative Bézout coefficient of `A` modulo `M`.
For a coprime prefix this is the inverse used to enumerate final factors. -/
def carmichaelInverseResidue (A M : ℕ) : ℕ :=
  (A.gcdA M % (M : ℤ)).toNat

/-- The computed residue lies below a positive modulus. -/
theorem carmichaelInverseResidue_lt (A : ℕ) {M : ℕ} (hM : 0 < M) :
    carmichaelInverseResidue A M < M := by
  have hmz : (M : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hM.ne'
  apply Int.ofNat_lt.mp
  rw [carmichaelInverseResidue, Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)]
  exact Int.emod_lt _ hmz

/-- Multiplication by the prefix product sends its computed inverse to one
modulo a positive coprime modulus, by the extended Euclidean identity. -/
theorem carmichaelInverseResidue_modEq {A M : ℕ} (hM : 0 < M) (hcop : A.Coprime M) :
    A * carmichaelInverseResidue A M ≡ 1 [MOD M] := by
  have hmz : (M : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hM.ne'
  apply Int.natCast_modEq_iff.mp
  rw [Int.natCast_mul, carmichaelInverseResidue, Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)]
  exact
    ((Int.mod_modEq (A.gcdA M) M).mul_left A).trans
      (by simpa only [hcop.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq A M)

/-- A positive final factor meets the lcm divisibility condition exactly when
it belongs to the residue class computed by extended Euclid. -/
theorem carmichael_completion_euclid {A M q : ℕ} (hM : 0 < M) (hcop : A.Coprime M) (hA : 0 < A)
    (hq : 0 < q) : M ∣ A * q - 1 ↔ q ≡ carmichaelInverseResidue A M [MOD M] := by
  rw [← Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (Nat.mul_pos hA hq))]
  have hi := carmichaelInverseResidue_modEq hM hcop
  exact
    ⟨fun h ↦ (h.symm.trans hi.symm).cancel_left_of_coprime (by rw [Nat.gcd_comm, hcop.gcd_eq_one]),
      fun h ↦ ((h.mul_left A).trans hi).symm⟩

/-- Enumerate final primes by their single admissible residue class.
It suffices to inspect the quotient indices between the largest prefix
prime and the maximum remaining size. -/
def carmichaelResidueCompletions (P : Finset ℕ) (B : ℕ) : Finset ℕ :=
  let A := ∏ p ∈ P, p
  let M := P.lcm (fun p ↦ p - 1)
  let r := carmichaelInverseResidue A M
  let q := fun i : ℕ ↦ r + M * i
  ((Finset.Icc (P.sup id / M) (B / A / M)).filter fun i ↦
        P.sup id < q i ∧ A * q i ≤ B ∧ q i - 1 ∣ A - 1 ∧ (q i).Prime).image
    (fun i ↦ A * q i)

/-- The residue-class scan and the divisor scan return the same completions
when the prefix product and its predecessor lcm are coprime. -/
theorem carmichaelResidueCompletions_eq (P : Finset ℕ) (B : ℕ) (hA : 1 < ∏ p ∈ P, p)
    (hM : 0 < P.lcm (fun p ↦ p - 1)) (hcop : (∏ p ∈ P, p).Coprime (P.lcm (fun p ↦ p - 1))) :
    carmichaelResidueCompletions P B = carmichaelCompletions P B := by
  let A := ∏ p ∈ P, p
  let M := P.lcm (fun p ↦ p - 1)
  let r := carmichaelInverseResidue A M
  have hr : r < M := carmichaelInverseResidue_lt A hM
  ext n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_, hgt, hB, hdvd, hprime⟩ := Finset.mem_filter.mp hi
    let q := r + M * i
    have hq : 0 < q := hprime.pos
    have hres : q ≡ r [MOD M] := by
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_right M i
    have hm := (carmichael_completion_euclid hM hcop (zero_lt_one.trans hA) hq).mpr hres
    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel hq
    refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_filter.mpr ⟨?_, ?_⟩, congrArg (A * ·) hqeq⟩
    · rw [pairedDivisors_eq]
      exact Nat.mem_divisors.mpr ⟨hdvd, Nat.sub_ne_zero_of_lt hA⟩
    · rw [hqeq]
      exact ⟨hB, hm, fun p hp ↦ (Finset.le_sup (f := id) hp).trans_lt hgt, hprime⟩
  · intro hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hdiv, hB, hmod, hgt, hprime⟩ := Finset.mem_filter.mp hd
    rw [pairedDivisors_eq] at hdiv
    let q := d + 1
    have hres := (carmichael_completion_euclid hM hcop (zero_lt_one.trans hA) hprime.pos).mp hmod
    change q % M = r % M at hres
    have hqmod : q % M = r := hres.trans (Nat.mod_eq_of_lt hr)
    have heq : r + M * (q / M) = q := hqmod ▸ Nat.mod_add_div q M
    have hs : P.sup id < q := Finset.sup_lt_iff hprime.pos |>.mpr hgt
    have hqB : q ≤ B / A :=
      (Nat.le_div_iff_mul_le (zero_lt_one.trans hA)).mpr (by simpa only [mul_comm] using hB)
    refine
      Finset.mem_image.mpr
        ⟨q / M,
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hs.le, Nat.div_le_div_right hqB⟩, ?_⟩,
          congrArg (A * ·) heq⟩
    change
      P.sup id < r + M * (q / M) ∧
        A * (r + M * (q / M)) ≤ B ∧ r + M * (q / M) - 1 ∣ A - 1 ∧ (r + M * (q / M)).Prime
    rw [heq]
    exact ⟨hs, hB, (Nat.mem_divisors.mp hdiv).1, hprime⟩

/-- A certified positive inverse residue gives the arithmetic checks for
each completion. A finite certificate can supply that residue directly,
then check only the possible quotient indices. -/
theorem completion_index_of_residue {P : Finset ℕ} {B n r : ℕ} (hA : 0 < ∏ p ∈ P, p)
    (hM : 0 < P.lcm (fun p ↦ p - 1)) (hcop : (∏ p ∈ P, p).Coprime (P.lcm (fun p ↦ p - 1)))
    (hr₀ : 0 < r) (hr : r < P.lcm (fun p ↦ p - 1))
    (hm : P.lcm (fun p ↦ p - 1) ∣ (∏ p ∈ P, p) * r - 1) (hn : n ∈ carmichaelCompletions P B) :
    let A := ∏ p ∈ P, p
    let M := P.lcm (fun p ↦ p - 1)
    ∃ i ∈ Finset.Icc (P.sup id / M) (B / A / M),
      let q := r + M * i
      P.sup id < q ∧ A * q ≤ B ∧ q - 1 ∣ A - 1 ∧ q.Prime ∧ n = A * q := by
  intro A M
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hdiv, hB, hmod, hgt, hprime⟩ := Finset.mem_filter.mp hd
  rw [pairedDivisors_eq] at hdiv
  let q := d + 1
  have hqres := (carmichael_completion_modEq hcop hA hprime.pos).mp hmod
  have hrres := (carmichael_completion_modEq hcop hA hr₀).mp hm
  have hres : q % M = r % M := hqres.trans hrres.symm
  have hqmod : q % M = r := hres.trans (Nat.mod_eq_of_lt hr)
  have heq : r + M * (q / M) = q := hqmod ▸ Nat.mod_add_div q M
  have hs : P.sup id < q := (Finset.sup_lt_iff hprime.pos).mpr hgt
  have hqB : q ≤ B / A := (Nat.le_div_iff_mul_le hA).mpr (by simpa only [mul_comm] using hB)
  refine ⟨q / M, Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hs.le, Nat.div_le_div_right hqB⟩, ?_⟩
  dsimp only
  rw [heq]
  exact ⟨hs, hB, (Nat.mem_divisors.mp hdiv).1, hprime, rfl⟩

/-- Use the residue-class scan when its index interval is shorter than a
scan through the square root of the prefix predecessor. -/
def adaptiveCompletions (P : Finset ℕ) (B : ℕ) : Finset ℕ :=
  let A := ∏ p ∈ P, p
  let M := P.lcm (fun p ↦ p - 1)
  if 1 < A ∧ 0 < M ∧ A.Coprime M ∧ B / A / M + 1 - P.sup id / M ≤ (A - 1).sqrt then
    carmichaelResidueCompletions P B
  else carmichaelCompletions P B

/-- Both choices in the adaptive scan have the same completeness contract. -/
theorem adaptiveCompletions_eq (P : Finset ℕ) (B : ℕ) :
    adaptiveCompletions P B = carmichaelCompletions P B := by
  unfold adaptiveCompletions
  dsimp only
  split
  · rename_i h
    exact carmichaelResidueCompletions_eq P B h.1 h.2.1 h.2.2.1
  · rfl

/-- Each completion of a nonempty prime prefix is Carmichael. The listed
divisor pays the last factor's predecessor, while the recorded lcm
checks the predecessors of all earlier factors. -/
theorem carmichael_of_mem_completions {P : Finset ℕ} {n B : ℕ} (hP : P.Nonempty)
    (hp : ∀ p ∈ P, p.Prime) (hn : n ∈ carmichaelCompletions P B) : Nat.IsCarmichael n := by
  let A := ∏ p ∈ P, p
  let M := P.lcm (fun p ↦ p - 1)
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hdA, _, hM, hgt, hq⟩ := Finset.mem_filter.mp hd
  rw [pairedDivisors_eq] at hdA
  let q := d + 1
  have hqP : q ∉ P := fun h ↦ (lt_irrefl q) (hgt q h)
  have hA : 1 ≤ A := Finset.one_le_prod (fun p h ↦ (hp p h).one_lt.le)
  have hmod :=
    (Nat.modEq_of_dvd' hA (Nat.mem_divisors.mp hdA).1).mul
      (Nat.modEq_of_dvd' (Nat.succ_pos d) (dvd_refl d))
  rw [one_mul] at hmod
  have hlcm : Nat.lcm M d ∣ A * q - 1 := Nat.lcm_dvd hM hmod.dvd'
  have hprod : (∏ p ∈ insert q P, p) = A * q := (Finset.prod_insert hqP).trans (Nat.mul_comm q A)
  rw [← hprod]
  apply isCarmichael_finset_prime_product (K := Nat.lcm M d)
  · intro p hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hq
    · exact hp p h
  · rw [Finset.card_insert_of_notMem hqP]
    exact Nat.succ_le_succ (Finset.card_pos.mpr hP)
  · intro p hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact Nat.dvd_lcm_right M d
    · exact (Finset.dvd_lcm h : p - 1 ∣ M).trans (Nat.dvd_lcm_left M d)
  · rw [hprod]
    exact hlcm

/-- Enumerate increasing prime prefixes by recording the current prefix and
extending it by a candidate that fits both arithmetic pruning conditions.
Fuel bounds the number of additional factors. -/
def carmichaelPrefixes (C : Finset ℕ) (B : ℕ) : ℕ → Finset ℕ → ℕ → List (Finset ℕ)
  | 0, P, _ => [P]
  | fuel + 1, P, last =>
    let A := ∏ p ∈ P, p
    let D := C.filter (fun p ↦ last < p ∧ A * p ^ 2 ≤ B)
    P ::
      (D.filter fun p ↦ (A * p).Coprime ((insert p P).lcm (fun q ↦ q - 1))).sort.flatMap
        (fun p ↦ carmichaelPrefixes D B fuel (insert p P) p)

/-- The product test used to extend an increasing prefix follows from the
presence of both the new prime and the larger final prime in the number. -/
private theorem carmichael_prefix_mul_sq {n q p : ℕ} (hc : Nat.IsCarmichael n)
    (hq : q ∈ n.primeFactors) (hpq : p ≤ q) (P : Finset ℕ) (hp : p ∉ P)
    (hP : insert p P ⊆ n.primeFactors.erase q) : (∏ r ∈ P, r) * p ^ 2 ≤ n := by
  have hs : (∏ r ∈ insert p P, r) ≤ ∏ r ∈ n.primeFactors.erase q, r :=
    Finset.prod_le_prod_of_subset_of_one_le hP fun r hr _ ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).one_lt.le
  calc
    (∏ r ∈ P, r) * p ^ 2 ≤ (∏ r ∈ insert p P, r) * q := by
      rw [Finset.prod_insert hp, pow_two, ← mul_assoc, mul_comm (∏ r ∈ P, r) p]
      exact Nat.mul_le_mul_left _ hpq
    _ ≤ n :=
      (Nat.mul_le_mul_right q hs).trans_eq
        ((Finset.prod_erase_mul _ (fun r ↦ r) hq).trans
          (Nat.prod_primeFactors_of_squarefree hc.squarefree))

/-- The increasing prefix search reaches any target before a larger final
prime, provided the unused target factors are among the candidates and
fit in the remaining fuel. Pruning retains the genuine factorization. -/
theorem carmichael_prefixes_complete {n B q : ℕ} (hc : Nat.IsCarmichael n) (hB : n ≤ B)
    (hq : q ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ q) (C T : Finset ℕ)
    (hT : T ⊆ n.primeFactors.erase q) (fuel : ℕ) (P : Finset ℕ) (last : ℕ) (hP : P ⊆ T)
    (hC : T \ P ⊆ C) (hnext : ∀ p ∈ T \ P, last < p) (hfuel : (T \ P).card ≤ fuel) :
    T ∈ carmichaelPrefixes C B fuel P last := by
  induction fuel generalizing C P last with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have heq := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hP
    exact List.mem_singleton.mpr heq
  | succ fuel ih =>
    by_cases hdiff : (T \ P).Nonempty
    · let p := (T \ P).min' hdiff
      have hp := Finset.min'_mem (T \ P) hdiff
      have hpT := (Finset.mem_sdiff.mp hp).1
      have hpP := (Finset.mem_sdiff.mp hp).2
      have hnew : insert p P ⊆ T := Finset.insert_subset_iff.mpr ⟨hpT, hP⟩
      have hsub := hnew.trans hT
      let D := C.filter (fun r ↦ last < r ∧ (∏ a ∈ P, a) * r ^ 2 ≤ B)
      have hD : T \ P ⊆ D := by
        intro r hr
        obtain ⟨hrT, hrP⟩ := Finset.mem_sdiff.mp hr
        have hrsub := (Finset.insert_subset_iff.mpr ⟨hrT, hP⟩).trans hT
        have hmul :=
          (carmichael_prefix_mul_sq hc hq (hmax r (Finset.mem_of_mem_erase (hT hrT))) P hrP
                hrsub).trans
            hB
        exact Finset.mem_filter.mpr ⟨hC hr, hnext r hr, hmul⟩
      have hprefix : insert p P ⊆ n.primeFactors := hsub.trans (Finset.erase_subset _ _)
      have hdvd :=
        (Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ r) hprefix).trans (Nat.prod_primeFactors_dvd n)
      rw [Finset.prod_insert hpP, mul_comm p (∏ r ∈ P, r)] at hdvd
      have hcop := carmichael_prefix_coprime hc hdvd (insert p P) hprefix
      have hmore : ∀ r ∈ T \ insert p P, p < r := by
        intro r hr
        rw [Finset.sdiff_insert] at hr
        exact
          lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hr))
            (Ne.symm (Finset.mem_erase.mp hr).1)
      have hleft : (T \ insert p P).card ≤ fuel := by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hp]
        exact Nat.pred_le_pred hfuel
      apply List.mem_cons_of_mem
      have hDC : T \ insert p P ⊆ D := by
        rw [Finset.sdiff_insert]
        exact (Finset.erase_subset _ _).trans hD
      refine List.mem_flatMap.mpr ⟨p, ?_, ih D (insert p P) p hnew hDC hmore hleft⟩
      rw [Finset.mem_sort]
      exact Finset.mem_filter.mpr ⟨hD hp, hcop⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp hdiff
      have heq := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hP
      exact List.mem_cons.mpr (Or.inl heq)

/-- Every recorded prefix uses only its starting factors and additional
candidates from the supplied set. -/
private theorem carmichael_prefixes_subset {C : Finset ℕ} {B fuel last : ℕ} {P T : Finset ℕ}
    (hT : T ∈ carmichaelPrefixes C B fuel P last) : T ⊆ P ∪ C := by
  induction fuel generalizing C P last with
  | zero =>
    rw [List.mem_singleton.mp hT]
    exact Finset.subset_union_left
  | succ fuel ih =>
    rcases List.mem_cons.mp hT with rfl | h
    · exact Finset.subset_union_left
    · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
      rw [Finset.mem_sort] at hp
      have hpD := (Finset.mem_filter.mp hp).1
      apply (ih h).trans
      exact
        Finset.union_subset
          (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hpD).1, Finset.subset_union_left⟩)
          ((Finset.filter_subset _ _).trans Finset.subset_union_right)

/-- Complete each prefix that has room for a Carmichael factorization. -/
def completeCarmichaelPrefixes (B : ℕ) (prefixes : List (Finset ℕ)) : List ℕ :=
  (prefixes.filter (fun P ↦ 2 ≤ P.card)).flatMap (fun P ↦ (adaptiveCompletions P B).sort)

/-- Enumerate bounded Carmichael numbers by increasing prefixes and their
last-prime completions. Prefix primes lie below the square root of the
bound, and the binary logarithm of the bound supplies enough fuel. -/
def carmichaelSearch (B : ℕ) : List ℕ :=
  completeCarmichaelPrefixes B (carmichaelPrefixes (Nat.primesLE B.sqrt) B B.log2 ∅ 0)

/-- Enumerate just the branch with the given first prime. This isolates
the finite checks for different first primes. -/
def carmichaelSearchBranch (B p : ℕ) : List ℕ :=
  completeCarmichaelPrefixes B (carmichaelPrefixes (Nat.primesLE B.sqrt) B (B.log2 - 1) {p} p)

/-- Limit a first-prime branch's initial supply to primes whose square fits
after multiplication by the first prime. -/
def carmichaelSearchRestrictedBranch (B p : ℕ) : List ℕ :=
  completeCarmichaelPrefixes B (carmichaelPrefixes (Nat.primesLE (B / p).sqrt) B (B.log2 - 1) {p} p)

/-- Restricting the initial prime supply has the same effect as the first
size filter in the unrestricted branch. The subsequently recorded prefixes agree. -/
theorem restrictedBranch_eq (B : ℕ) {p : ℕ} (hp : 0 < p) :
    carmichaelSearchRestrictedBranch B p = carmichaelSearchBranch B p := by
  unfold carmichaelSearchRestrictedBranch carmichaelSearchBranch
  congr 1
  cases B.log2 - 1 with
  | zero => rfl
  | succ fuel =>
    rw [carmichaelPrefixes, carmichaelPrefixes]
    have heq :
      (Nat.primesLE (B / p).sqrt).filter (fun r ↦ p < r ∧ p * r ^ 2 ≤ B) =
        (Nat.primesLE B.sqrt).filter (fun r ↦ p < r ∧ p * r ^ 2 ≤ B) := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hr, hprime⟩, hlt, hsize⟩
        exact ⟨⟨hr.trans (Nat.sqrt_le_sqrt (Nat.div_le_self _ _)), hprime⟩, hlt, hsize⟩
      · rintro ⟨⟨_, hprime⟩, hlt, hsize⟩
        exact
          ⟨⟨Nat.le_sqrt'.mpr
                ((Nat.le_div_iff_mul_le hp).mpr (by simpa only [mul_comm] using hsize)),
              hprime⟩,
            hlt, hsize⟩
    dsimp only
    rw [Finset.prod_singleton, heq]

/-- A branch has no completions when the interval for its second prime
contains no primes. This verifies an empty branch by checking only that interval. -/
theorem restrictedBranch_eq_nil {B p : ℕ} (h : ∀ q ∈ Finset.Ioc p (B / p).sqrt, ¬q.Prime) :
    carmichaelSearchRestrictedBranch B p = [] := by
  unfold carmichaelSearchRestrictedBranch
  have hs : completeCarmichaelPrefixes B [{p}] = [] := by
    simp only [completeCarmichaelPrefixes, List.filter_cons, Finset.card_singleton,
      decide_eq_true_eq, show ¬2 ≤ (1 : ℕ) by decide, ite_false, List.filter_nil, List.flatMap_nil]
  cases B.log2 - 1 with
  | zero => exact hs
  | succ
    fuel =>
    have hD : (Nat.primesLE (B / p).sqrt).filter (fun q ↦ p < q ∧ p * q ^ 2 ≤ B) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨⟨hupper, hprime⟩, hlower, _⟩ := by
        simpa only [Finset.mem_filter, Nat.mem_primesLE] using hq
      exact h q (Finset.mem_Ioc.mpr ⟨hlower, hupper⟩) hprime
    rw [carmichaelPrefixes]
    dsimp only
    rw [Finset.prod_singleton, hD, Finset.filter_empty, Finset.sort_empty, List.flatMap_nil]
    exact hs

/-- A recorded prefix retains its starting factors and their common lower bound,
since every added factor exceeds the current last factor. -/
private theorem carmichael_prefix_lower {C P T : Finset ℕ} {B fuel a last : ℕ} (h₀ : ∀ p ∈ P, a ≤ p)
    (hlast : a ≤ last) (ht : T ∈ carmichaelPrefixes C B fuel P last) : P ⊆ T ∧ ∀ p ∈ T, a ≤ p := by
  induction fuel generalizing C P last with
  | zero =>
    rw [List.mem_singleton.mp ht]
    exact ⟨Finset.Subset.rfl, h₀⟩
  | succ fuel ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨Finset.Subset.rfl, h₀⟩
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp h
    rw [Finset.mem_sort] at hp
    have hD := (Finset.mem_filter.mp hp).1
    have hp' := hlast.trans (Finset.mem_filter.mp hD).2.1.le
    have hinit : ∀ x ∈ insert p P, a ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp'
      · exact h₀ x hx
    obtain ⟨hs, hx⟩ := ih hinit hp' hm
    exact ⟨(Finset.subset_insert _ _).trans hs, hx⟩

/-- Filtering the initial supply preserves every recorded prefix whose factors
satisfy the filter. Each selected factor persists to the final prefix, and
the size and coprimality filters commute with the added predicate. -/
theorem carmichael_prefixes_restrict {C P T : Finset ℕ} {B fuel last : ℕ} (ok : ℕ → Prop)
    [DecidablePred ok] (ht : T ∈ carmichaelPrefixes C B fuel P last) (hok : ∀ p ∈ T, ok p) :
    T ∈ carmichaelPrefixes (C.filter ok) B fuel P last := by
  induction fuel generalizing C P last with
  | zero => exact ht
  | succ fuel ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact List.mem_cons_self
    let fits := fun p : ℕ ↦ last < p ∧ (∏ a ∈ P, a) * p ^ 2 ≤ B
    let good := fun p : ℕ ↦ ((∏ a ∈ P, a) * p).Coprime ((insert p P).lcm (fun a ↦ a - 1))
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp h
    change p ∈ ((C.filter fits).filter good).sort at hp
    rw [Finset.mem_sort] at hp
    obtain ⟨hfit, hgood⟩ := Finset.mem_filter.mp hp
    have hcontain := (carmichael_prefix_lower (fun _ _ ↦ Nat.zero_le _) (Nat.zero_le p) hm).1
    have hpok := hok p (hcontain (Finset.mem_insert_self p P))
    have hd : (C.filter ok).filter fits = (C.filter fits).filter ok := by
      rw [Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr fun _ _ ↦ and_comm
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨p, ?_, ?_⟩
    · change p ∈ (((C.filter ok).filter fits).filter good).sort
      rw [Finset.mem_sort, hd]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfit, hpok⟩, hgood⟩
    · change T ∈ carmichaelPrefixes ((C.filter ok).filter fits) B fuel (insert p P) p
      rw [hd]
      exact ih hm

/-- Search a first-prime branch with an additional filter on its supply of
prefix primes. The final-prime completion retains the ordinary search rules. -/
def carmichaelSearchFilteredBranch (ok : ℕ → Prop) [DecidablePred ok] (B p : ℕ) : List ℕ :=
  completeCarmichaelPrefixes B
    (carmichaelPrefixes ((Nat.primesLE (B / p).sqrt).filter ok) B (B.log2 - 1) {p} p)

/-- A branch member remains after filtering if all of its prime divisors pass
the filter. Every factor in its recorded prefix is one of those divisors. -/
theorem mem_carmichaelSearchFilteredBranch {B p n : ℕ} (ok : ℕ → Prop) [DecidablePred ok]
    (hp : p.Prime) (hn : n ∈ carmichaelSearchRestrictedBranch B p)
    (hok : ∀ q : ℕ, q.Prime → q ∣ n → ok q) : n ∈ carmichaelSearchFilteredBranch ok B p := by
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨ht, hcard⟩ := List.mem_filter.mp hP
  have hm' := hm
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm'
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm'
  have hkeep (q : ℕ) (hq : q ∈ P) : ok q := by
    apply hok q ?_ ((Finset.dvd_prod_of_mem (fun a ↦ a) hq).trans (dvd_mul_right _ _))
    rcases Finset.mem_union.mp (carmichael_prefixes_subset ht hq) with h | h
    · exact Finset.mem_singleton.mp h ▸ hp
    · exact Nat.prime_of_mem_primesLE h
  exact
    List.mem_flatMap.mpr
      ⟨P, List.mem_filter.mpr ⟨carmichael_prefixes_restrict ok ht hkeep, hcard⟩, hm⟩

/-- An output of the first-prime branch is divisible by that prime and
is at least its cube, because it has two prefix factors and a larger last factor. -/
theorem carmichael_branch_dvd_cube {B p n : ℕ} (hp : 0 < p) (hn : n ∈ carmichaelSearchBranch B p) :
    p ∣ n ∧ p ^ 3 ≤ n := by
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨hs, hcard⟩ := List.mem_filter.mp hP
  have hinit : ∀ x ∈ ({p} : Finset ℕ), p ≤ x := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  obtain ⟨hsub, hmin⟩ := carmichael_prefix_lower hinit (le_refl p) hs
  have hpP : p ∈ P := hsub (Finset.mem_singleton_self p)
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨_, _, _, hgt, _⟩ := Finset.mem_filter.mp hd
  refine ⟨(Finset.dvd_prod_of_mem (fun a ↦ a) hpP).trans (dvd_mul_right _ _), ?_⟩
  have htwo : p ^ 2 ≤ ∏ a ∈ P, a := by
    calc
      p ^ 2 ≤ p ^ P.card := pow_le_pow_right₀ hp (of_decide_eq_true hcard)
      _ = ∏ a ∈ P, p := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod hmin
  rw [pow_succ]
  exact Nat.mul_le_mul htwo ((hgt p hpP).le)

/-- Every prime divisor of an output in the branch at a prime `p` is at least
`p`. The prefix contains only primes at least `p`, and the last prime is larger
than every prefix factor. -/
theorem carmichael_branch_prime_ge {B p n q : ℕ} (hp : p.Prime)
    (hn : n ∈ carmichaelSearchBranch B p) (hq : q.Prime) (hd : q ∣ n) : p ≤ q := by
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨hs, _⟩ := List.mem_filter.mp hP
  have hinit : ∀ x ∈ ({p} : Finset ℕ), p ≤ x := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  obtain ⟨hsub, hmin⟩ := carmichael_prefix_lower hinit (le_refl p) hs
  have hprime (a : ℕ) (ha : a ∈ P) : a.Prime := by
    rcases Finset.mem_union.mp (carmichael_prefixes_subset hs ha) with h | h
    · exact Finset.mem_singleton.mp h ▸ hp
    · exact Nat.prime_of_mem_primesLE h
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  obtain ⟨d, hD, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨_, _, _, hgt, hlast⟩ := Finset.mem_filter.mp hD
  rcases hq.dvd_mul.mp hd with h | h
  · obtain ⟨a, ha, hva⟩ := (hq.prime.dvd_finsetProd_iff id).mp h
    have he := ((Nat.dvd_prime (hprime a ha)).mp hva).resolve_left hq.ne_one
    exact he ▸ hmin a ha
  · have he := ((Nat.dvd_prime hlast).mp h).resolve_left hq.ne_one
    exact he ▸ (hgt p (hsub (Finset.mem_singleton_self p))).le

/-- If four factors at least as large as the branch prime exceed the bound,
every output has exactly three ordered prime factors. Apply the product
bound to the prefix and recover its two factors by erasing the first prime. -/
theorem carmichael_branch_three_factors {B p n : ℕ} (hp : p.Prime) (hB : B < p ^ 4)
    (hn : n ∈ carmichaelSearchBranch B p) :
    ∃ q r : ℕ, p < q ∧ q < r ∧ q.Prime ∧ r.Prime ∧ n = p * q * r := by
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨hs, hcard⟩ := List.mem_filter.mp hP
  have hinit : ∀ x ∈ ({p} : Finset ℕ), p ≤ x := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  obtain ⟨hsub, hmin⟩ := carmichael_prefix_lower hinit (le_refl p) hs
  have hpP := hsub (Finset.mem_singleton_self p)
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  obtain ⟨d, hD, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨_, hb, _, hgt, hlast⟩ := Finset.mem_filter.mp hD
  have hcap : P.card < 3 := by
    apply lt_of_not_ge
    intro h
    have hprod : p ^ 3 ≤ ∏ a ∈ P, a :=
      calc
        p ^ 3 ≤ p ^ P.card := pow_le_pow_right₀ hp.pos h
        _ = ∏ a ∈ P, p := (Finset.prod_const _).symm
        _ ≤ _ := Finset.prod_le_prod hmin
    apply (not_le_of_gt hB)
    rw [pow_succ]
    exact (Nat.mul_le_mul hprod (hgt p hpP).le).trans hb
  have heq : P.card = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp hcap) (of_decide_eq_true hcard)
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hpP, heq])
  have hqErase : q ∈ P.erase p := hq ▸ Finset.mem_singleton_self q
  obtain ⟨hqNe, hqP⟩ := Finset.mem_erase.mp hqErase
  have hqp : q.Prime := by
    rcases Finset.mem_union.mp (carmichael_prefixes_subset hs hqP) with h | h
    · exact (hqNe (Finset.mem_singleton.mp h)).elim
    · exact Nat.prime_of_mem_primesLE h
  refine ⟨q, d + 1, lt_of_le_of_ne (hmin q hqP) hqNe.symm, hgt q hqP, hqp, hlast, ?_⟩
  rw [← Finset.prod_erase_mul P (fun a ↦ a) hpP, hq, Finset.prod_singleton, mul_comm q p]

/-- A bounded search can be certified one first-prime branch at a time.
The empty prefix has no completions. At the first step every prime
in the initial candidate set meets the size and coprimality checks. -/
theorem mem_carmichaelSearch_iff_branch {B n : ℕ} (hB : 2 ≤ B) :
    n ∈ carmichaelSearch B ↔ ∃ p ∈ Nat.primesLE B.sqrt, n ∈ carmichaelSearchBranch B p := by
  let C := Nat.primesLE B.sqrt
  have hpos : B ≠ 0 := ((by decide : 0 < 2).trans_le hB).ne'
  have hlog : 1 ≤ B.log2 := (Nat.le_log2 hpos).mpr (by simpa only [pow_one] using hB)
  have hf : B.log2 = B.log2 - 1 + 1 := (Nat.sub_add_cancel hlog).symm
  have hD : C.filter (fun p ↦ 0 < p ∧ (∏ a ∈ (∅ : Finset ℕ), a) * p ^ 2 ≤ B) = C := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hh := Nat.mem_primesLE.mp hp
    exact ⟨hh.2.pos, by simpa only [Finset.prod_empty, one_mul] using Nat.le_sqrt'.mp hh.1⟩
  have hcop :
    C.filter
        (fun p ↦
          ((∏ a ∈ (∅ : Finset ℕ), a) * p).Coprime ((insert p (∅ : Finset ℕ)).lcm (fun q ↦ q - 1))) =
      C := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    change ((∏ a ∈ (∅ : Finset ℕ), a) * p).Coprime (({p} : Finset ℕ).lcm (fun q ↦ q - 1))
    simp only [Finset.prod_empty, one_mul, Finset.lcm_singleton]
    rw [normalize_eq]
    exact
      (Nat.coprime_self_sub_right (Nat.prime_of_mem_primesLE hp).one_lt.le).mpr
        (Nat.coprime_one_right p)
  have heq :
    carmichaelPrefixes C B B.log2 ∅ 0 =
      ∅ :: C.sort.flatMap (fun p ↦ carmichaelPrefixes C B (B.log2 - 1) {p} p) := by
    conv_lhs => rw [hf]
    rw [carmichaelPrefixes]
    dsimp only
    rw [hD, hcop]
    simp only [Finset.insert_empty]
  change n ∈ completeCarmichaelPrefixes B (carmichaelPrefixes C B B.log2 ∅ 0) ↔ _
  rw [heq]
  have hzero : ¬2 ≤ (0 : ℕ) := by decide
  simp only [completeCarmichaelPrefixes, List.filter_cons, Finset.card_empty, decide_eq_true_eq,
    hzero, ite_false, List.filter_flatMap, List.mem_flatMap, Finset.mem_sort,
    carmichaelSearchBranch, C]
  exact
    ⟨fun ⟨a, ⟨p, hp, ha⟩, hm⟩ ↦ ⟨p, hp, a, ha, hm⟩, fun ⟨p, hp, a, ha, hm⟩ ↦ ⟨a, ⟨p, hp, ha⟩, hm⟩⟩

/-- Every Carmichael number at most the bound appears in the search. Find
its increasing prefix by the pruning theorem and finish at its largest prime. -/
theorem carmichael_mem_search {n B : ℕ} (hc : Nat.IsCarmichael n) (hB : n ≤ B) :
    n ∈ carmichaelSearch B := by
  have hP := Nat.nonempty_primeFactors.mpr (lt_trans (by decide : 1 < 2) hc.two_lt)
  let q := n.primeFactors.max' hP
  let T := n.primeFactors.erase q
  let C := Nat.primesLE B.sqrt
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  have hC : T ⊆ C := by
    intro p hp
    have hn := Finset.mem_of_mem_erase hp
    have hsq : p ^ 2 ≤ n := by
      simpa only [Finset.prod_empty, one_mul] using
        carmichael_prefix_mul_sq hc hq (hmax p hn) ∅ (Finset.notMem_empty p)
          (Finset.singleton_subset_iff.mpr hp)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (hsq.trans hB), Nat.prime_of_mem_primeFactors hn⟩
  have hTwo : 2 ≤ T.card := by
    change 2 ≤ (n.primeFactors.erase q).card
    rw [Finset.card_erase_of_mem hq]
    exact Nat.pred_le_pred hc.three_le_card_primeFactors
  have hfuel : T.card ≤ B.log2 := by
    have hn : 0 < n := (by decide : 0 < 2).trans hc.two_lt
    apply (Nat.le_log2 (hn.trans_le hB).ne').mpr
    calc
      2 ^ T.card = ∏ p ∈ T, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ T, p :=
        Finset.prod_le_prod fun p hp ↦
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
      _ ≤ B :=
        (Nat.le_of_dvd hn
              ((Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ r) (Finset.erase_subset _ _)).trans
                (Nat.prod_primeFactors_dvd n))).trans
          hB
  refine List.mem_flatMap.mpr ⟨T, List.mem_filter.mpr ⟨?_, decide_eq_true hTwo⟩, ?_⟩
  · apply
      carmichael_prefixes_complete hc hB hq hmax C T (Finset.Subset.rfl) B.log2 ∅ 0
        (Finset.empty_subset _)
    · simpa only [Finset.sdiff_empty] using hC
    · exact fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)).pos
    · simpa only [Finset.sdiff_empty] using hfuel
  · rw [Finset.mem_sort, adaptiveCompletions_eq]
    exact carmichael_mem_completions hc hB

/-- Every output of the search is Carmichael, since it completes a
nonempty prefix consisting of primes from the initial candidate set. -/
theorem carmichael_of_mem_search {B n : ℕ} (hn : n ∈ carmichaelSearch B) : Nat.IsCarmichael n := by
  obtain ⟨P, hP, hm⟩ := List.mem_flatMap.mp hn
  obtain ⟨hs, hcard⟩ := List.mem_filter.mp hP
  have hpos : 0 < P.card := (by decide : 0 < 2).trans_le (of_decide_eq_true hcard)
  have hsub : P ⊆ Nat.primesLE B.sqrt := by
    simpa only [Finset.empty_union] using carmichael_prefixes_subset hs
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  exact
    carmichael_of_mem_completions (Finset.card_pos.mp hpos)
      (fun p hp ↦ Nat.prime_of_mem_primesLE (hsub hp)) hm

/-- The search list represents precisely the Carmichael numbers up to the bound. -/
theorem mem_carmichaelSearch_iff {B n : ℕ} :
    n ∈ carmichaelSearch B ↔ Nat.IsCarmichael n ∧ n ≤ B := by
  refine ⟨fun hn ↦ ⟨carmichael_of_mem_search hn, ?_⟩, fun h ↦ carmichael_mem_search h.1 h.2⟩
  obtain ⟨P, _, hm⟩ := List.mem_flatMap.mp hn
  rw [Finset.mem_sort, adaptiveCompletions_eq] at hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  exact (Finset.mem_filter.mp hd).2.1

/--
Inputs: a finite set of distinct primes `S`, a coprime pair `k,L`, and
representations `p = d * k + 1` with `d ∣ L`; also the product of `S` is one
modulo `L`.

Claim: the product of `S` is a Carmichael number.

Content: every factor is one modulo `k`, while the given unit product gives
one modulo `L`; coprimality combines these into the Korselt modulus `k * L`.

Proof: combine the two product congruences, convert the result to divisibility,
and apply the existing finite prime-product Korselt theorem.

Role: turns Proposition 1.3's subgroup product into the Carmichael product
used by the strong Miller-Rabin construction.
-/
theorem carmichael_primeProduct_of_progression {S : Finset ℕ} (L k : ℕ) (hkL : Nat.Coprime k L)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hcard : 2 ≤ S.card)
    (hprogression : ∀ p ∈ S, ∃ d, d ∣ L ∧ p = d * k + 1) (hproductL : (∏ p ∈ S, (p : ZMod L)) = 1) :
    Nat.IsCarmichael (∏ p ∈ S, p) ∧ (∀ p ∈ S, p - 1 ∣ k * L) ∧ k * L ∣ (∏ p ∈ S, p) - 1 := by
  have hmodK : (∏ p ∈ S, p) ≡ 1 [MOD k] := by
    exact
      Nat.ModEq.prod_one fun p hp => by
        obtain ⟨d, hd, hform⟩ := hprogression p hp
        have hpone : 1 ≤ p := by
          rw [hform]
          exact Nat.le_add_left 1 (d * k)
        have hkdvd : k ∣ p - 1 := by
          rw [hform, Nat.add_sub_cancel]
          exact ⟨d, by ac_rfl⟩
        exact ((Nat.modEq_iff_dvd' hpone).2 hkdvd).symm
  have hcastprod : ((∏ p ∈ S, p : ℕ) : ZMod L) = 1 := by
    calc
      _ = ∏ p ∈ S, (p : ZMod L) := map_prod (Nat.castRingHom (ZMod L)) (fun p : ℕ => p) S
      _ = 1 := hproductL
  have hmodL : (∏ p ∈ S, p) ≡ 1 [MOD L] :=
    (ZMod.natCast_eq_natCast_iff (∏ p ∈ S, p) 1 L).mp (hcastprod.trans (Nat.cast_one.symm))
  have hmodKL : (∏ p ∈ S, p) ≡ 1 [MOD k * L] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hkL).mp ⟨hmodK, hmodL⟩
  have hprodge : 1 ≤ ∏ p ∈ S, p :=
    Finset.one_le_prod fun p hp => Nat.le_of_lt (Nat.Prime.one_lt (hprime p hp))
  have hproductMod : k * L ∣ (∏ p ∈ S, p) - 1 := (Nat.modEq_iff_dvd' hprodge).mp hmodKL.symm
  have horder : ∀ p ∈ S, p - 1 ∣ k * L := by
    intro p hp
    obtain ⟨d, hd, hform⟩ := hprogression p hp
    exact NumberTheory.PrimeProducts.predecessor_dvd_mul_of_eq_mul_add_one hform hd
  exact ⟨isCarmichael_finset_prime_product hprime hcard horder hproductMod, horder, hproductMod⟩

/--
Inputs: the prime and divisibility conditions for a Carmichael product, and a
common Legendre sign for each positive base across all selected primes.

Claim: every base in `W` passes the strong Miller–Rabin test modulo the product.

Content: the prime-factor characterization transfers the selected-prime
conditions to the full product; the local sign criterion then proves passage.

Proof: obtain the Carmichael size and squarefreeness facts, transfer each local
hypothesis to a prime divisor, prove the product odd from the residue condition,
and apply the finite-base criterion from P1.

Role: this connects the P2 prime-product construction to the P1 Miller–Rabin
criterion once the common-sign subset has been supplied.
-/
theorem strongPass_all_of_finset_prime_product {S : Finset ℕ} {K : ℕ} (W : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hcard : 2 ≤ S.card) (horder : ∀ p ∈ S, p - 1 ∣ K)
    (hproductMod : K ∣ (∏ p ∈ S, p) - 1) (hpMod : ∀ p ∈ S, p % 4 = 3) (hbase : ∀ b ∈ W, 0 < b)
    (hbp : ∀ b ∈ W, ∀ p ∈ S, ¬p ∣ b)
    (hcommon :
      ∀ b ∈ W,
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ S, ∀ (hp : Nat.Prime p), @legendreSym p ⟨hp⟩ b = σ) :
    ∀ b ∈ W, PrimeTest.StrongMillerRabinPass (∏ p ∈ S, p) (b : ZMod (∏ p ∈ S, p)) := by
  let a : ℕ := ∏ p ∈ S, p
  have hoddProduct := NumberTheory.PrimeProducts.odd_finset_product_of_mod_four_eq_three hpMod
  have hCarm := isCarmichael_finset_prime_product hprime hcard horder hproductMod
  obtain ⟨ha2, _, hsq, _⟩ := (Nat.isCarmichael_iff_korselt.mp hCarm)
  have ha1 : 1 < a := by
    dsimp only [a]
    exact lt_trans (by decide : 1 < 2) ha2
  have hzero : a ≠ 0 := by
    intro hz
    exact (Nat.ne_of_gt (lt_trans (by decide : 0 < 2) ha2)) hz
  have hmod' : ∀ r, Nat.Prime r → r ∣ a → r % 4 = 3 := by
    intro r hr hrdvd
    obtain ⟨p, hp, hEq⟩ :=
      NumberTheory.PrimeProducts.exists_eq_of_prime_dvd_finset_prime_product hprime hr
        (by simpa only [a] using hrdvd)
    rw [← hEq]
    exact hpMod p hp
  have hK' : ∀ r, Nat.Prime r → r ∣ a → r - 1 ∣ a - 1 := by
    intro r hr hrdvd
    obtain ⟨p, hp, hEq⟩ :=
      NumberTheory.PrimeProducts.exists_eq_of_prime_dvd_finset_prime_product hprime hr
        (by simpa only [a] using hrdvd)
    rw [← hEq]
    exact dvd_trans (horder p hp) (by simpa only [a] using hproductMod)
  have hbp' : ∀ b ∈ W, ∀ r, Nat.Prime r → r ∣ a → ¬r ∣ b := by
    intro b hb r hr hrdvd hrb
    obtain ⟨p, hp, hEq⟩ :=
      NumberTheory.PrimeProducts.exists_eq_of_prime_dvd_finset_prime_product hprime hr
        (by simpa only [a] using hrdvd)
    rw [← hEq] at hrb
    exact hbp b hb p hp hrb
  have hcommon' :
    ∀ b ∈ W,
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ r, (hr : Nat.Prime r) → r ∣ a → @legendreSym r ⟨hr⟩ b = σ := by
    intro b hb
    obtain ⟨σ, hσ, hleg⟩ := hcommon b hb
    refine ⟨σ, hσ, ?_⟩
    intro r hr hrdvd
    obtain ⟨p, hp, hEq⟩ :=
      NumberTheory.PrimeProducts.exists_eq_of_prime_dvd_finset_prime_product hprime hr
        (by simpa only [a] using hrdvd)
    subst r
    exact hleg p hp (hprime p hp)
  change ∀ b ∈ W, PrimeTest.StrongMillerRabinPass a (b : ZMod a)
  exact
    strongPass_all_of_common_legendre_sign W ha1 hoddProduct hsq hzero hmod' hK' hbase hbp' hcommon'

end PseudoPrime.PrimeTest.MillerRabin.AGP
