/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import PseudoPrime.PrimeTest.MillerRabin.LocalFermatKernel

/-! # Distinct signs of small smooth products in a local subgroup -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

variable {M B : ℕ} {H : Subgroup (ZMod M)ˣ}

private theorem smooth_mem (hp : ∀ p : ℕ, p.Prime → p ≤ B →
    ∃ u : (ZMod M)ˣ, u ∈ H ∧ (u : ZMod M) = (p : ZMod M))
    (a : ℕ) (ha : a ∈ Nat.smoothNumbers (B + 1)) :
    ∃ u : (ZMod M)ˣ, u ∈ H ∧ (u : ZMod M) = (a : ZMod M) := by
  induction a using Nat.recOnMul with
  | zero => exact ((Nat.mem_smoothNumbers.mp ha).1 rfl).elim
  | one => exact ⟨1, H.one_mem, by rw [Units.val_one, Nat.cast_one]⟩
  | prime p h => exact hp p h (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp ha p h (dvd_refl p)))
  | mul a b ia ib =>
    have h := Nat.mem_smoothNumbers'.mp ha
    obtain ⟨u, hu, eu⟩ := ia (Nat.mem_smoothNumbers'.mpr fun p hq hd ↦
      h p hq (dvd_mul_of_dvd_left hd b))
    obtain ⟨v, hv, ev⟩ := ib (Nat.mem_smoothNumbers'.mpr fun p hq hd ↦
      h p hq (dvd_mul_of_dvd_right hd a))
    exact ⟨u * v, H.mul_mem hu hv, by rw [Units.val_mul, eu, ev, Nat.cast_mul]⟩

private theorem small_sum {a b : ℕ} (ho : Odd M) (ha : a ≤ M / 2) (hb : b ≤ M / 2) :
    a + b < M := by
  have hd := Nat.mod_add_div M 2
  rw [Nat.odd_iff.mp ho] at hd
  linarith only [hd, ha, hb]

private theorem separate_signs {a b : ℕ} (ho : Odd M)
    (ha : a ∈ Nat.smoothNumbersUpTo (M / 2) (B + 1))
    (hb : b ∈ Nat.smoothNumbersUpTo (M / 2) (B + 1)) :
    (a : ZMod M) ≠ -(b : ZMod M) := by
  obtain ⟨hla, hsa⟩ := Nat.mem_smoothNumbersUpTo.mp ha
  have hp := Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.mp hsa).1
  have hl := small_sum ho hla (Nat.mem_smoothNumbersUpTo.mp hb).1
  intro he
  have hz : ((a + b : ℕ) : ZMod M) = 0 := by rw [Nat.cast_add, he, neg_add_cancel]
  exact Nat.not_dvd_of_pos_of_lt (Nat.add_pos_left hp b) hl ((ZMod.natCast_eq_zero_iff _ _).mp hz)

/-- For odd M, a subgroup containing minus one and all primes through B
contains both signs of every positive B-smooth integer at most M/2.
Inject the signed products using their representatives in opposite halves. -/
theorem smooth_twice_le_card (ho : Odd M) (hn : (-1 : (ZMod M)ˣ) ∈ H)
    (hp : ∀ p : ℕ, p.Prime → p ≤ B →
      ∃ u : (ZMod M)ˣ, u ∈ H ∧ (u : ZMod M) = (p : ZMod M)) :
    2 * (Nat.smoothNumbersUpTo (M / 2) (B + 1)).card ≤ Nat.card H := by
  let S := Nat.smoothNumbersUpTo (M / 2) (B + 1)
  choose u hu eu using fun a : S ↦ smooth_mem hp a.val (Nat.mem_smoothNumbersUpTo.mp a.prop).2
  let v (a : S) : H := ⟨u a, hu a⟩
  let t : H := ⟨-1, hn⟩
  let g (x : Bool × S) : H := if x.1 then t * v x.2 else v x.2
  have he (a : S) : ((v a).val : ZMod M) = (a.val : ZMod M) := eu a
  have hl (a : S) : a.val < M :=
    (Nat.le_add_right _ a.val).trans_lt (small_sum ho (Nat.mem_smoothNumbersUpTo.mp a.prop).1
      (Nat.mem_smoothNumbersUpTo.mp a.prop).1)
  have hv : Function.Injective v := by
    intro a b h
    apply Subtype.ext
    have hcast := (he a).symm.trans ((congrArg (fun x : H ↦ (x.val : ZMod M)) h).trans (he b))
    simpa only [ZMod.val_natCast_of_lt (hl a), ZMod.val_natCast_of_lt (hl b)] using
      congrArg ZMod.val hcast
  have hne (a b : S) : v a ≠ t * v b := by
    intro h
    apply separate_signs ho a.prop b.prop
    rw [← he a, h, Subgroup.coe_mul, Units.val_mul, he b]
    change (-1 : ZMod M) * (b.val : ZMod M) = _
    rw [neg_one_mul]
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    cases i <;> cases j
    · exact congrArg (Prod.mk false) (hv h)
    · exact (hne a b h).elim
    · exact (hne b a h.symm).elim
    · exact congrArg (Prod.mk true) (hv (mul_left_cancel (a := t) h))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    S] using
    Nat.card_le_card_of_injective g hg

end PseudoPrime.PrimeTestBounds.MillerRabin
