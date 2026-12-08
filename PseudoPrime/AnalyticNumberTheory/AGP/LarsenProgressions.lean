/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import PseudoPrime.NumberTheory.PrimeFiniteProductInjective

/-! # Admissible progression blocks for the Larsen prime supply -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- At a prime, zero and one possible root from each form account for at
most `F.card + 1` exclusions. Take the remaining residues in `[0,p)`. -/
private theorem larsen_local_residues {p R : ℕ} (hp : p.Prime) (F : Finset ℕ) :
    ∃ A : Finset ℕ,
      p - (F.card + 1) ≤ A.card ∧ ∀ b ∈ A, b < p ∧ ¬p ∣ b ∧ ∀ d ∈ F, ¬p ∣ 2 * R * d * b + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let root (d : ℕ) : ZMod p := -(((2 * R * d : ℕ) : ZMod p)⁻¹)
  let B : Finset (ZMod p) := insert 0 (F.image root)
  have hB : B.card ≤ F.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  let A : Finset (ZMod p) := Finset.univ \ B
  have hA : p - (F.card + 1) ≤ A.card := by
    have h := Finset.le_card_sdiff B (Finset.univ : Finset (ZMod p))
    rw [Finset.card_univ, ZMod.card] at h
    exact (Nat.sub_le_sub_left hB p).trans h
  refine ⟨A.image ZMod.val, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ (ZMod.val_injective p)]
  intro b hb
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hb
  have hx := (Finset.mem_sdiff.mp hxA).2
  have hx₀ : x ≠ 0 := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
  refine ⟨x.val_lt, ?_, ?_⟩
  · intro h
    exact hx₀ ((ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 h))
  · intro d hd h
    let a : ZMod p := ((2 * R * d : ℕ) : ZMod p)
    have he : a * x + 1 = 0 := by
      simpa only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val] using
        (ZMod.natCast_eq_zero_iff _ _).2 h
    have ha : a ≠ 0 := by
      intro h₀
      rw [h₀, zero_mul, zero_add] at he
      exact one_ne_zero he
    have hmul : a * x = -1 := eq_neg_of_add_eq_zero_left he
    have hx' : x = root d := by
      calc
        x = a⁻¹ * (a * x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = root d := by rw [hmul, mul_neg, mul_one]
    exact hx (hx' ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem root hd))

/-- For pairwise coprime positive moduli, combine prescribed sets of local
remainders by CRT. The images have the product cardinality because equality
of the global representatives implies equality of each chosen remainder. -/
private theorem larsen_crt_residues (T : Finset ℕ) (A : ℕ → Finset ℕ) (hpos : ∀ p ∈ T, p ≠ 0)
    (hpair : (↑T : Set ℕ).Pairwise Nat.Coprime) (hA : ∀ p ∈ T, ∀ b ∈ A p, b < p) :
    ∃ C : Finset ℕ,
      C.card = (∏ p ∈ T, (A p).card) ∧ ∀ c ∈ C, c < (∏ p ∈ T, p) ∧ ∀ p ∈ T, c % p ∈ A p := by
  classical
  let a (f : ∀ p ∈ T, ℕ) (p : ℕ) := if hp : p ∈ T then f p hp else 0
  let crt (f : ∀ p ∈ T, ℕ) := Nat.chineseRemainderOfFinset (a f) id T hpos hpair
  let c (f : ∀ p ∈ T, ℕ) := (crt f).val
  have hrem {f : ∀ p ∈ T, ℕ} (hf : f ∈ T.pi A) {p : ℕ} (hp : p ∈ T) : c f % p = f p hp := by
    have h := (crt f).property p hp
    change c f % p = a f p % p at h
    rwa [show a f p = f p hp from dite_eq_left hp,
      Nat.mod_eq_of_lt (hA p hp _ (Finset.mem_pi.mp hf p hp))] at h
  have hinj : (↑(T.pi A) : Set (∀ p ∈ T, ℕ)).InjOn c := by
    intro f hf g hg he
    funext p hp
    rw [← hrem hf hp, ← hrem hg hp, he]
  refine ⟨(T.pi A).image c, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_pi]
  · intro n hn
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hn
    refine ⟨Nat.chineseRemainderOfFinset_lt_prod (a f) id hpos hpair, ?_⟩
    intro p hp
    rw [hrem hf hp]
    exact Finset.mem_pi.mp hf p hp

/-- For each divisor block, count the odd residue classes modulo twice the
auxiliary prime product that are coprime to that product and make every
constant term coprime to it. CRT multiplies the local lower bounds. -/
theorem larsen_residue_count (P F : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, p.Prime) (h₂ : 2 ∉ P) :
    let D := ∏ p ∈ P, p
    ∃ C : Finset ℕ,
      (∏ p ∈ P, (p - (F.card + 1))) ≤ C.card ∧
        ∀ c ∈ C, c < 2 * D ∧ Odd c ∧ c.Coprime D ∧ ∀ d ∈ F, (2 * R * d * c + 1).Coprime D := by
  classical
  intro D
  let T := insert 2 P
  have hlocal (p : ℕ) (hpP : p ∈ P) := larsen_local_residues (R := R) (hp p hpP) F
  let A (p : ℕ) := if hpP : p ∈ P then Classical.choose (hlocal p hpP) else {1}
  have hprime (p : ℕ) (hpT : p ∈ T) : p.Prime :=
    (Finset.mem_insert.mp hpT).elim (fun h ↦ h ▸ Nat.prime_two) (hp p)
  have hpair : (↑T : Set ℕ).Pairwise Nat.Coprime := fun p hpT q hqT h ↦
    (Nat.coprime_primes (hprime p hpT) (hprime q hqT)).mpr h
  have hA {p b : ℕ} (hpP : p ∈ P) (hb : b ∈ A p) :
    b < p ∧ ¬p ∣ b ∧ ∀ d ∈ F, ¬p ∣ 2 * R * d * b + 1 := by
    rw [show A p = Classical.choose (hlocal p hpP) from dite_eq_left hpP] at hb
    exact (Classical.choose_spec (hlocal p hpP)).2 b hb
  have hlt (p : ℕ) (hpT : p ∈ T) (b : ℕ) (hb : b ∈ A p) : b < p := by
    rcases Finset.mem_insert.mp hpT with (rfl | hpP)
    · rw [show A 2 = {1} from dite_eq_right h₂, Finset.mem_singleton] at hb
      exact hb ▸ Nat.one_lt_two
    · exact (hA hpP hb).1
  obtain ⟨C, hC, hgood⟩ := larsen_crt_residues T A (fun p hpT ↦ (hprime p hpT).ne_zero) hpair hlt
  change C.card = ∏ p ∈ insert 2 P, (A p).card at hC
  rw [Finset.prod_insert h₂, show A 2 = {1} from dite_eq_right h₂, Finset.card_singleton,
    one_mul] at hC
  refine ⟨C, ?_, ?_⟩
  · rw [hC]
    apply Finset.prod_le_prod
    intro p hpP
    rw [show A p = Classical.choose (hlocal p hpP) from dite_eq_left hpP]
    exact (Classical.choose_spec (hlocal p hpP)).1
  · intro c hc
    obtain ⟨hc₀, hcRem⟩ := hgood c hc
    change c < ∏ p ∈ insert 2 P, p at hc₀
    rw [Finset.prod_insert h₂] at hc₀
    have hodd := hcRem 2 (Finset.mem_insert_self 2 P)
    rw [show A 2 = {1} from dite_eq_right h₂, Finset.mem_singleton] at hodd
    refine ⟨hc₀, Nat.odd_iff.mpr hodd, ?_, ?_⟩
    · apply Nat.Coprime.prod_right
      intro p hpP
      have hmod : c ≡ c % p [MOD p] := (Nat.mod_modEq c p).symm
      exact
        ((hp p hpP).coprime_iff_not_dvd.2
            (fun h ↦
              (hA hpP (hcRem p (Finset.mem_insert_of_mem hpP))).2.1
                ((hmod.dvd_iff (dvd_refl p)).mp h))).symm
    · intro d hd
      apply Nat.Coprime.prod_right
      intro p hpP
      have hmod : c ≡ c % p [MOD p] := (Nat.mod_modEq c p).symm
      have he := ((Nat.ModEq.refl (2 * R * d)).mul hmod).add (Nat.ModEq.refl 1)
      exact
        ((hp p hpP).coprime_iff_not_dvd.2
            (fun h ↦
              (hA hpP (hcRem p (Finset.mem_insert_of_mem hpP))).2.2 d hd
                ((he.dvd_iff (dvd_refl p)).mp h))).symm

/-- Choose an odd residue coprime to the auxiliary prime product such that
every constant term is also coprime to it. The local counts are positive
when each auxiliary prime exceeds the number of forms plus one. -/
theorem exists_larsen_residue (P F : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, p.Prime) (h₂ : 2 ∉ P)
    (hcard : ∀ p ∈ P, F.card + 1 < p) :
    let D := ∏ p ∈ P, p
    ∃ c < 2 * D, Odd c ∧ c.Coprime D ∧ ∀ d ∈ F, (2 * R * d * c + 1).Coprime D := by
  obtain ⟨C, hC, hgood⟩ := larsen_residue_count P F R hp h₂
  have hpos : 0 < ∏ p ∈ P, (p - (F.card + 1)) :=
    Finset.prod_pos (fun p hpP ↦ Nat.sub_pos_of_lt (hcard p hpP))
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (hpos.trans_le hC)
  exact ⟨c, hgood c hc⟩

/-- The actual affine forms in the variable `t` obtained by setting
`h = 2*D*t+c` in the Larsen progression. -/
def larsenForm (D R c d t : ℕ) : ℕ :=
  2 * R * d * (2 * D * t + c) + 1

/-- The form's affine coefficients in the sieve variable. -/
theorem larsen_form_affine (D R c d t : ℕ) :
    larsenForm D R c d t = (4 * R * D * d) * t + (2 * R * d * c + 1) := by
  rw [larsenForm]
  ring

/-- The leading and constant coefficients of an affine form are coprime
when its constant term is coprime to the squarefree modulus. -/
theorem larsen_form_coprime {D R c d : ℕ} (hc : (2 * R * d * c + 1).Coprime D) :
    (4 * R * D * d).Coprime (2 * R * d * c + 1) := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rw [show 4 * R * D * d = (2 * R * d) * (2 * D) by ring] at hpa
  have hn : ¬p ∣ 2 * R * d := fun hd ↦
    hp.not_dvd_one ((Nat.dvd_add_iff_right (hd.trans (dvd_mul_right _ c))).mpr hpb)
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hpa).resolve_left hn) with h₂ | hD
  · exact hn (h₂.trans ((dvd_mul_right 2 R).trans (dvd_mul_right _ d)))
  · exact (hp.coprime_iff_not_dvd.mp (hc.symm.coprime_dvd_left hD)) hpb

/-- Distinct divisors give two affine forms with nonzero determinant when
the modulus and common coefficient are positive. -/
theorem larsen_form_determinant_ne {D R c d e : ℕ} (hD : 0 < D) (hR : 0 < R) (hde : d ≠ e) :
    (4 * R * D * d) * (2 * R * e * c + 1) ≠ (4 * R * D * e) * (2 * R * d * c + 1) := by
  intro h
  have hpos : 0 < 4 * R * D := Nat.mul_pos (Nat.mul_pos (by decide) hR) hD
  have he : (4 * R * D * d) * (2 * R * e * c) = (4 * R * D * e) * (2 * R * d * c) := by ring
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, he] at h
  exact hde (Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h))

/-- Both sieve coefficients are at most `4*R*D²`. The strict bound
on the chosen residue absorbs the unit in the constant term. -/
theorem larsen_form_coeff_le {D R c d : ℕ} (hR : 0 < R) (hd : 0 < d) (hdD : d ≤ D)
    (hc : c < 2 * D) : 4 * R * D * d ≤ 4 * R * D ^ 2 ∧ 2 * R * d * c + 1 ≤ 4 * R * D ^ 2 := by
  have ha : 4 * R * D * d ≤ 4 * R * D ^ 2 := by
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hdD
  have hb :=
    Nat.succ_le_of_lt
      (Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos (Nat.mul_pos (by decide : (0 : ℕ) < 2) hR) hd))
  rw [show 2 * R * d * (2 * D) = 4 * R * D * d by ring] at hb
  exact ⟨ha, hb.trans ha⟩

/-- With odd common quotient factors, every candidate is three modulo four.
This is the parity condition needed by the downstream sign selection. -/
theorem larsen_form_mod_four {D R c d t : ℕ} (hR : Odd R) (hd : Odd d) (hc : Odd c) :
    larsenForm D R c d t % 4 = 3 := by
  have hh : Odd (2 * D * t + c) :=
    (show Even (2 * D * t) by
          rw [Nat.mul_assoc]
          exact even_two_mul _).add_odd
      hc
  obtain ⟨j, hj⟩ := (hR.mul hd).mul hh
  rw [larsenForm, show 2 * R * d * (2 * D * t + c) = 2 * (R * d * (2 * D * t + c)) by ring, hj]
  rw [show 2 * (2 * j + 1) + 1 = 3 + 4 * j by ring, Nat.add_mul_mod_self_left]

/-- Once the sieve produces primes, the shared parameter gives the quotient
used in the short-product certificate. Its coprimality with `D` is
independent of the sieve parameter because that parameter varies by `2*D`. -/
theorem larsen_form_shared_quotient {D R c t : ℕ} (hc : c.Coprime D) (hR : (2 * R).Coprime D) :
    let k := 2 * R * (2 * D * t + c)
    k.Coprime D ∧ ∀ d : ℕ, larsenForm D R c d t = d * k + 1 := by
  have hh : (2 * D * t + c).Coprime D := by
    rw [show 2 * D * t + c = c + (2 * t) * D by ring, Nat.coprime_add_mul_right_left]
    exact hc
  refine ⟨hR.mul_left hh, fun d ↦ ?_⟩
  rw [larsenForm]
  ring

/-- Recover a divisor of `D` from the corresponding affine value. The common
quotient is coprime to `D`, so taking the gcd removes its contribution. -/
theorem larsen_form_gcd_sub_one {D R c d t : ℕ} (hd : d ∣ D) (hc : c.Coprime D)
    (hR : (2 * R).Coprime D) : (larsenForm D R c d t - 1).gcd D = d := by
  obtain ⟨hk, h⟩ := larsen_form_shared_quotient (t := t) hc hR
  rw [h d, Nat.add_sub_cancel, hk.gcd_mul_right_cancel, Nat.gcd_eq_left hd]

/-- Distinct selected divisors give distinct affine values, even when the
residue and sieve parameter vary. This retains the size of a set of endpoints. -/
theorem larsen_forms_injOn {ι : Type*} {S : Set ι} {D R : ℕ} (c d t : ι → ℕ)
    (hR : (2 * R).Coprime D) (hd : ∀ i ∈ S, d i ∣ D) (hc : ∀ i ∈ S, (c i).Coprime D)
    (hi : S.InjOn d) : S.InjOn (fun i ↦ larsenForm D R (c i) (d i) (t i)) := by
  intro i hiS j hjS hij
  apply hi hiS hjS
  have h := congrArg (fun q : ℕ ↦ (q - 1).gcd D) hij
  exact
    (larsen_form_gcd_sub_one (t := t i) (hd i hiS) (hc i hiS) hR).symm.trans
      (h.trans (larsen_form_gcd_sub_one (t := t j) (hd j hjS) (hc j hjS) hR))

/-- If the sieve parameters lie between `H` and `2 * H` and the larger
endpoint uses a divisor at most `R * H`, its affine value is at most the
square of the other endpoint's value. This supplies the zero-mode size bound. -/
theorem larsen_form_le_other_sq {D R H c₁ c₂ d₁ d₂ t₁ t₂ : ℕ} (hd₁ : d₁ ≤ R * H) (hd₂ : 1 ≤ d₂)
    (h₁ : 2 * D * t₁ + c₁ ≤ 2 * H) (h₂ : H ≤ 2 * D * t₂ + c₂) :
    larsenForm D R c₁ d₁ t₁ ≤ larsenForm D R c₂ d₂ t₂ ^ 2 := by
  have hlo : 2 * R * H ≤ 2 * R * d₂ * (2 * D * t₂ + c₂) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left (2 * R) hd₂) h₂
  have hhi := Nat.mul_le_mul (Nat.mul_le_mul_left (2 * R) hd₁) h₁
  have hs : 2 * R * (R * H) * (2 * H) = (2 * R * H) ^ 2 := by ring
  rw [hs] at hhi
  rw [larsenForm, larsenForm]
  exact
    (Nat.add_le_add_right hhi 1).trans
      (Nat.le_trans
        (by
          rw [show (2 * R * H + 1) ^ 2 = (2 * R * H) ^ 2 + 1 + 2 * (2 * R * H) by ring]
          exact Nat.le_add_right _ _)
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlo 1) 2))

/-- The progression block is admissible at every prime. At primes dividing
`D` use the constant-term condition. At primes dividing `2R` all forms
are one, and otherwise choose the parameter with `2*D*t+c = 0` modulo the prime. -/
theorem larsen_forms_admissible {D R c : ℕ} (F : Finset ℕ)
    (hc : ∀ d ∈ F, (2 * R * d * c + 1).Coprime D) :
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ d ∈ F, ¬p ∣ larsenForm D R c d t := by
  intro p hp
  by_cases hD : p ∣ D
  · refine ⟨0, fun d hd ↦ ?_⟩
    rw [larsenForm, mul_zero, zero_add]
    exact (hp.coprime_iff_not_dvd.mp ((hc d hd).symm.coprime_dvd_left hD))
  let : Fact p.Prime := ⟨hp⟩
  by_cases hR : p ∣ 2 * R
  · refine ⟨0, fun d _ h ↦ ?_⟩
    have ha : ((2 * R : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hR
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [larsenForm, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ha, zero_mul, zero_mul, zero_add,
      Nat.cast_one] at hz
    exact one_ne_zero hz
  have hp₂ : p ≠ 2 := fun h ↦ hR.elim (h ▸ dvd_mul_right 2 R)
  have h2p : ¬p ∣ 2 := fun hd ↦ hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  let A : ZMod p := ((2 * D : ℕ) : ZMod p)
  have hA : A ≠ 0 := fun h ↦ (hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).elim h2p hD
  let x : ZMod p := A⁻¹ * -(c : ZMod p)
  have hx : A * (x.val : ZMod p) + c = 0 := by
    rw [ZMod.natCast_zmod_val]
    dsimp only [x]
    rw [← mul_assoc, mul_inv_cancel₀ hA, one_mul, neg_add_cancel]
  refine ⟨x.val, fun d _ hd ↦ ?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [larsenForm, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hz
  simp only [A, Nat.cast_mul, Nat.cast_ofNat] at hx
  rw [hx, mul_zero, zero_add] at hz
  exact one_ne_zero hz

/-- Combine the locally admissible Larsen classes at all primes up
to `2 * k`. The resulting fixed modulus contains the excluded small
primes, and every form is coprime to it in the chosen class. -/
public theorem larsen_initial_class {ι : Type*} [Fintype ι] {D R c : ℕ} (d : ι ↪ ℕ)
    (hcop : ∀ i, (2 * R * d i * c + 1).Coprime D) :
    let P := (Finset.range (2 * Fintype.card ι + 1)).filter Nat.Prime
    let W := ∏ p ∈ P, p
    0 < W ∧
      (∀ p, p.Prime → p ≤ 2 * Fintype.card ι → p ∣ W) ∧
      ∃ v < W, ∀ i, (4 * R * D * d i * v + (2 * R * d i * c + 1)).Coprime W := by
  classical
  intro P W
  let F := Finset.univ.map d
  have hF : ∀ n ∈ F, (2 * R * n * c + 1).Coprime D := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    exact hcop i
  have hp (p : ℕ) (h : p ∈ P) := (Finset.mem_filter.mp h).2
  have hlocal (p : ℕ) (h : p ∈ P) := larsen_forms_admissible F hF p (hp p h)
  let a (p : ℕ) := if h : p ∈ P then (hlocal p h).choose else 0
  have hP₀ (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hp p h).ne_zero
  have hpair : (↑P : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp' q hq' hne
    exact
      (hp p hp').coprime_iff_not_dvd.mpr
        (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq (hp p hp') (hp q hq')).mp h))
  let v := Nat.chineseRemainderOfFinset a id P hP₀ hpair
  refine
    ⟨Finset.prod_pos (fun p h ↦ (hp p h).pos), ?_, v.val,
      Nat.chineseRemainderOfFinset_lt_prod a id hP₀ hpair, ?_⟩
  · intro p hpr hple
    exact
      Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hple), hpr⟩)
  · intro i
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    rw [Nat.coprime_comm, (hp p h).coprime_iff_not_dvd]
    intro hd
    have hv : v.val ≡ (hlocal p h).choose [MOD p] := by
      have hv := v.property p h
      change v.val ≡ a p [MOD p] at hv
      rwa [show a p = (hlocal p h).choose from dite_eq_left h] at hv
    have hv' := (hv.mul_left (4 * R * D * d i)).add_right (2 * R * d i * c + 1)
    have hd' := hv'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    have hmem : d i ∈ F := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact
      (hlocal p h).choose_spec _ hmem
        (by
          rw [larsen_form_affine]
          exact Nat.modEq_zero_iff_dvd.mp hd')

/-- At a residue strictly below `2 * D`, the constant coefficient of a Larsen form
is strictly less than its slope when both auxiliary factors are positive. -/
theorem larsen_form_const_lt_slope {D R c d : ℕ} (hR : 0 < R) (hd : 0 < d) (hc : c < 2 * D) :
    2 * R * d * c + 1 < 4 * R * D * d := by
  have h : 2 ≤ 2 * R * d := by
    have h' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hR) hd
    simpa only [Nat.mul_one] using h'
  calc
    _ < 2 * R * d * c + 2 * R * d := by
      have hh := Nat.add_lt_add_left (one_lt_two.trans_le h) (2 * R * d * c)
      simpa only [Nat.add_assoc] using hh
    _ = 2 * R * d * (c + 1) := (Nat.mul_succ _ _).symm
    _ ≤ 2 * R * d * (2 * D) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- At any usable residue, a divisor block gives primitive and pairwise independent
Larsen forms. Their constants are positive and strictly smaller than their slopes,
their slopes have a common bound, and the family is admissible at every prime. -/
theorem larsen_sieve_at_residue {D R c : ℕ} (F : Finset ℕ) (hD : 0 < D) (hR : 0 < R)
    (hc : c < 2 * D) (hdiv : ∀ d ∈ F, d ∣ D) (hcop : ∀ d ∈ F, (2 * R * d * c + 1).Coprime D) :
    (∀ d ∈ F,
        0 < 2 * R * d * c + 1 ∧
          2 * R * d * c + 1 < 4 * R * D * d ∧
          (4 * R * D * d).Coprime (2 * R * d * c + 1) ∧ 4 * R * D * d ≤ 4 * R * D ^ 2) ∧
      (∀ d ∈ F,
        ∀ b ∈ F,
          d ≠ b → (4 * R * D * d) * (2 * R * b * c + 1) ≠ (4 * R * D * b) * (2 * R * d * c + 1)) ∧
      ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ d ∈ F, ¬p ∣ larsenForm D R c d t := by
  refine ⟨?_, (fun _ _ _ _ h ↦ larsen_form_determinant_ne hD hR h), larsen_forms_admissible F hcop⟩
  intro d hd
  have hd₀ := Nat.pos_of_dvd_of_pos (hdiv d hd) hD
  exact
    ⟨Nat.succ_pos _, larsen_form_const_lt_slope hR hd₀ hc, larsen_form_coprime (hcop d hd),
      (larsen_form_coeff_le hR hd₀ (Nat.le_of_dvd hD (hdiv d hd)) hc).1⟩

/-- An odd exceptional prime removed from both auxiliary prime sets divides no
slope of a Larsen form indexed by a divisor of the retained product. -/
theorem larsen_slope_avoids_prime {P S : Finset ℕ} {j d : ℕ} (hj : j.Prime) (hj₂ : j ≠ 2)
    (hP : ∀ p ∈ P, p.Prime) (hS : ∀ p ∈ S, p.Prime) (hjP : j ∉ P) (hjS : j ∉ S)
    (hd : d ∣ P.prod id) : ¬j ∣ 4 * (S.prod id) * (P.prod id) * d := by
  have hprod {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (hn : j ∉ F) : ¬j ∣ F.prod id := by
    intro h
    obtain ⟨p, hp, hjp⟩ := (hj.prime.dvd_finsetProd_iff _).mp h
    exact hn ((Nat.prime_dvd_prime_iff_eq hj (hF p hp)).mp hjp ▸ hp)
  have h₂ : ¬j ∣ 2 := fun h ↦ hj₂ ((Nat.prime_dvd_prime_iff_eq hj Nat.prime_two).mp h)
  have h₄ : ¬j ∣ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide]
    exact fun h ↦ (hj.dvd_mul.mp h).elim h₂ h₂
  have hD := hprod hP hjP
  have hR := hprod hS hjS
  intro h
  exact
    (hj.dvd_mul.mp h).elim
      (fun h ↦ (hj.dvd_mul.mp h).elim (fun h ↦ (hj.dvd_mul.mp h).elim h₄ hR) hD)
      (fun h ↦ hD (h.trans hd))

/-- The CRT residue produces a block of primitive, pairwise independent,
admissible forms. The coefficient bound is uniform in the divisor set,
and every candidate has the residue needed for the quadratic sign class. -/
theorem larsen_sieve_block (P F : Finset ℕ) (R : ℕ) (hR : Odd R) (hp : ∀ p ∈ P, p.Prime)
    (h₂ : 2 ∉ P) (hcard : ∀ p ∈ P, F.card + 1 < p) (hdiv : ∀ d ∈ F, d ∣ ∏ p ∈ P, p) :
    let D := ∏ p ∈ P, p
    ∃ c < 2 * D,
      Odd c ∧
        c.Coprime D ∧
        (∀ d ∈ F,
          (4 * R * D * d).Coprime (2 * R * d * c + 1) ∧
            4 * R * D * d ≤ 4 * R * D ^ 2 ∧ 2 * R * d * c + 1 ≤ 4 * R * D ^ 2) ∧
        (∀ d ∈ F,
          ∀ e ∈ F,
            d ≠ e → (4 * R * D * d) * (2 * R * e * c + 1) ≠ (4 * R * D * e) * (2 * R * d * c + 1)) ∧
        (∀ d ∈ F, ∀ t, larsenForm D R c d t % 4 = 3) ∧
        ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ d ∈ F, ¬p ∣ larsenForm D R c d t := by
  let D := ∏ p ∈ P, p
  obtain ⟨c, hc, ho, hcop, hf⟩ := exists_larsen_residue P F R hp h₂ hcard
  have hD : 0 < D := Finset.prod_pos (fun p hm ↦ (hp p hm).pos)
  have hDo : Odd D := by
    apply Nat.not_even_iff_odd.mp
    intro he
    obtain ⟨p, hm, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (even_iff_two_dvd.mp he)
    exact h₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hm)).mp hd ▸ hm)
  refine ⟨c, hc, ho, hcop, ?_, ?_, ?_, larsen_forms_admissible F hf⟩
  · intro d hm
    have hd := hdiv d hm
    exact
      ⟨larsen_form_coprime (hf d hm),
        larsen_form_coeff_le hR.pos (Nat.pos_of_dvd_of_pos hd hD) (Nat.le_of_dvd hD hd) hc⟩
  · exact fun _ _ _ _ hne ↦ larsen_form_determinant_ne hD hR.pos hne
  · exact fun d hm _ ↦ larsen_form_mod_four hR (hDo.of_dvd_nat (hdiv d hm)) ho

/-- Count the allowed pairs of residue and sieve index for one divisor block.
If at least `r` residues each admit at least `s` indices, there are at least
`r * s` pairs, since fibers over distinct residues are disjoint. -/
private theorem larsen_sieve_pair_count (C : Finset ℕ) (T : ℕ → Finset ℕ) {r s : ℕ}
    (hC : r ≤ C.card) (hT : ∀ c ∈ C, s ≤ (T c).card) :
    let F := C.biUnion (fun c ↦ (T c).image (Prod.mk c))
    r * s ≤ F.card := by
  intro F
  have hdisj : (↑C : Set ℕ).PairwiseDisjoint (fun c ↦ (T c).image (Prod.mk c)) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro pair ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    exact hab (congrArg Prod.fst (hi.trans hj.symm))
  have hcard (c : ℕ) : ((T c).image (Prod.mk c)).card = (T c).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)
  change r * s ≤ (C.biUnion (fun c ↦ (T c).image (Prod.mk c))).card
  rw [Finset.card_biUnion hdisj]
  have hsum : C.card * s ≤ ∑ c ∈ C, ((T c).image (Prod.mk c)).card := by
    simpa only [nsmul_eq_mul, Nat.cast_id, hcard] using
      C.card_nsmul_le_sum (fun c ↦ (T c).card) s hT
  exact (Nat.mul_le_mul_right s hC).trans hsum

/-- Once each divisor block has at least `r` eligible residues and at least
`s` clean sieve indices per eligible residue, find a single pair shared by
at least `k` blocks. The size hypothesis compares the number of incidences
with `k` times the size of the ambient product of residues and sieve indices. -/
theorem larsen_common_sieve_parameter {ι : Type*} (I : Finset ι) (C U : Finset ℕ) (G : ι → Finset ℕ)
    (T : ι → ℕ → Finset ℕ) {r s k : ℕ} (hC : C.Nonempty) (hU : U.Nonempty)
    (hG : ∀ i ∈ I, G i ⊆ C ∧ r ≤ (G i).card) (hT : ∀ i ∈ I, ∀ c ∈ G i, T i c ⊆ U ∧ s ≤ (T i c).card)
    (hsize : C.card * U.card * k ≤ I.card * (r * s)) :
    ∃ c ∈ C, ∃ t ∈ U, ∃ J ⊆ I, k ≤ J.card ∧ ∀ i ∈ J, c ∈ G i ∧ t ∈ T i c := by
  classical
  let good (i : ι) (p : ℕ × ℕ) : Prop := p.1 ∈ G i ∧ p.2 ∈ T i p.1
  have hcount : ∀ i ∈ I, r * s ≤ ((C ×ˢ U).bipartiteAbove good i).card := by
    intro i hi
    refine
      (larsen_sieve_pair_count (G i) (T i) (hG i hi).2 (fun c hc ↦ (hT i hi c hc).2)).trans
        (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hpc
    exact
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hG i hi).1 hc, (hT i hi c hc).1 ht⟩, hc, ht⟩
  have hprod := hC.product hU
  have hex : ∃ p ∈ C ×ˢ U, k ≤ (I.bipartiteBelow good p).card := by
    by_contra h
    have hlt : ∀ p ∈ C ×ˢ U, (I.bipartiteBelow good p).card < k := fun p hp ↦
      Nat.lt_of_not_ge (fun hpk ↦ h ⟨p, hp, hpk⟩)
    have H := Finset.card_nsmul_lt_card_nsmul_of_le_of_lt good hprod hcount hlt
    rw [nsmul_eq_mul, nsmul_eq_mul, Finset.card_product] at H
    exact (not_lt_of_ge hsize) H
  obtain ⟨⟨c, t⟩, hp, hk⟩ := hex
  obtain ⟨hc, ht⟩ := Finset.mem_product.mp hp
  refine ⟨c, hc, t, ht, I.bipartiteBelow good (c, t), Finset.filter_subset _ _, hk, ?_⟩
  exact fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- Each factor in the prefix is at least four. Consequently any longer
prefix has at least four times the product of the shorter one. -/
private theorem larsen_prefix_factor_gap (f : ℕ → ℕ) {j k : ℕ} (hjk : j < k)
    (hf : ∀ r < k, 4 ≤ f r) : 4 * (∏ r ∈ Finset.range j, f r) ≤ ∏ r ∈ Finset.range k, f r := by
  have hpos : 0 < ∏ r ∈ Finset.range k, f r :=
    Finset.prod_pos (fun r hr ↦ (by decide : 0 < 4).trans_le (hf r (Finset.mem_range.mp hr)))
  have hd :=
    Finset.prod_dvd_prod_of_subset (Finset.range (j + 1)) (Finset.range k) f (Finset.range_mono hjk)
  calc
    _ ≤ (∏ r ∈ Finset.range j, f r) * f j := by
      rw [mul_comm 4]
      exact Nat.mul_le_mul_left _ (hf j hjk)
    _ = ∏ r ∈ Finset.range (j + 1), f r := (Finset.prod_range_succ f j).symm
    _ ≤ _ := Nat.le_of_dvd hpos hd

/-- Reserve `M - 1` primes of a finite auxiliary prime set `P`. Multiplying
each product from the remaining primes by the successive reserved products
gives `2 ^ (P.card - (M - 1))` disjoint blocks of `M` divisors. If all
primes are at least four, in each pair the larger divisor is at least four
times the smaller divisor, which supplies uniform logarithmic separation. -/
theorem larsen_divisor_blocks (P : Finset ℕ) (M : ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 4 ≤ p)
    (hM : M - 1 ≤ P.card) :
    let D := P.prod id
    ∃ (I : Finset (Finset ℕ)) (B : Finset ℕ → Finset ℕ),
      I.card = 2 ^ (P.card - (M - 1)) ∧
        (↑I : Set (Finset ℕ)).PairwiseDisjoint B ∧
        ∀ i ∈ I,
          (B i).card = M ∧
            (∀ d ∈ B i, 0 < d ∧ d ∣ D) ∧ ∀ d ∈ B i, ∀ e ∈ B i, e < d → 4 * e ≤ d := by
  classical
  intro D
  obtain ⟨R, hR, hRcard⟩ := Finset.exists_subset_card_eq hM
  let I := (P \ R).powerset
  let pick (r : ℕ) : ℕ := if hr : r < R.card then (R.equivFin.symm ⟨r, hr⟩).val else 1
  let pref (j : ℕ) : Finset ℕ := (Finset.range j).image pick
  let d (i : Finset ℕ) (j : ℕ) := i.prod id * ∏ r ∈ Finset.range j, pick r
  let B (i : Finset ℕ) := (Finset.range M).image (d i)
  have hI {i : Finset ℕ} (hi : i ∈ I) : i ⊆ P \ R := Finset.mem_powerset.mp hi
  have hbound {j : ℕ} (hj : j < M) : j ≤ R.card := hRcard.symm ▸ Nat.le_sub_one_of_lt hj
  have hpick {r : ℕ} (hr : r < R.card) : pick r ∈ R := by
    rw [show pick r = _ from dite_eq_left hr]
    exact (R.equivFin.symm ⟨r, hr⟩).property
  have hinj {j : ℕ} (hj : j < M) : (↑(Finset.range j) : Set ℕ).InjOn pick := by
    intro a ha b hb e
    have hag := (Finset.mem_range.mp ha).trans_le (hbound hj)
    have hbg := (Finset.mem_range.mp hb).trans_le (hbound hj)
    change pick a = pick b at e
    rw [show pick a = _ from dite_eq_left hag, show pick b = _ from dite_eq_left hbg] at e
    exact congrArg Fin.val (R.equivFin.symm.injective (Subtype.ext e))
  have hpre {j : ℕ} (hj : j < M) : pref j ⊆ R := by
    intro p hpref
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hpref
    exact hpick ((Finset.mem_range.mp hr).trans_le (hbound hj))
  have hu {i : Finset ℕ} {j : ℕ} (hi : i ∈ I) (hj : j < M) : i ∪ pref j ⊆ P :=
    Finset.union_subset ((hI hi).trans Finset.sdiff_subset) ((hpre hj).trans hR)
  have hsep {i : Finset ℕ} (hi : i ∈ I) : Disjoint i R :=
    Finset.disjoint_left.mpr fun _ hpI hpR ↦ (Finset.mem_sdiff.mp (hI hi hpI)).2 hpR
  have hd {i : Finset ℕ} {j : ℕ} (hi : i ∈ I) (hj : j < M) : d i j = (i ∪ pref j).prod id := by
    rw [Finset.prod_union ((hsep hi).mono_right (hpre hj)), Finset.prod_image (hinj hj)]
    rfl
  have hdpos {i : Finset ℕ} {j : ℕ} (hi : i ∈ I) (hj : j < M) : 0 < d i j := by
    rw [hd hi hj]
    exact Finset.prod_pos (fun p hpU ↦ (hp p (hu hi hj hpU)).1.pos)
  have hgap {i : Finset ℕ} {j k : ℕ} (hj : j < k) (hk : k < M) : 4 * d i j ≤ d i k := by
    have hf (r : ℕ) (hr : r < k) : 4 ≤ pick r := (hp _ (hR (hpick (hr.trans_le (hbound hk))))).2
    have h := Nat.mul_le_mul_left (i.prod id) (larsen_prefix_factor_gap pick hj hf)
    simpa only [d, mul_left_comm 4] using h
  have hrecover {i : Finset ℕ} {j : ℕ} (hi : i ∈ I) (hj : j < M) : (i ∪ pref j) \ R = i := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_iff_disjoint.mpr (hsep hi),
      Finset.sdiff_eq_empty_iff_subset.mpr (hpre hj), Finset.union_empty]
  refine ⟨I, B, ?_, ?_, ?_⟩
  · change (P \ R).powerset.card = _
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset hR, hRcard]
  · intro i hi i' hi' hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, he'⟩ := Finset.mem_image.mp hx'
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hsup :=
      NumberTheory.prime_finset_product_injective (fun p hpU ↦ (hp p (hu hi hj' hpU)).1)
        (fun p hpU ↦ (hp p (hu hi' hk' hpU)).1)
        ((hd hi hj').symm.trans ((he.trans he'.symm).trans (hd hi' hk')))
    exact
      hne
        ((hrecover hi hj').symm.trans
          ((congrArg (fun U : Finset ℕ ↦ U \ R) hsup).trans (hrecover hi' hk')))
  · intro i hi
    have hmono : StrictMonoOn (d i) (↑(Finset.range M) : Set ℕ) := by
      intro j hj k hk hjk
      have h := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4) (hdpos hi (Finset.mem_range.mp hj))
      rw [one_mul] at h
      exact h.trans_le (hgap hjk (Finset.mem_range.mp hk))
    refine ⟨(Finset.card_image_of_injOn hmono.injOn).trans (Finset.card_range M), ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_range.mp hj
      refine ⟨hdpos hi hj', ?_⟩
      rw [hd hi hj']
      exact Finset.prod_dvd_prod_of_subset _ _ id (hu hi hj')
    · intro x hx e he hex
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      have hkj : k < j := lt_of_not_ge (fun h ↦ (not_lt_of_ge (hmono.monotoneOn hj hk h)) hex)
      exact hgap hkj (Finset.mem_range.mp hj)

end PseudoPrime.AnalyticNumberTheory.AGP
