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
  have onto := (span_range_eq_top_iff_surjective_fintypeLinearCombination (ZMod 2) (flip row)).mp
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
  exact card_product_sign_preimage _
    ((factorSignProducts_surjective s h).comp (primeFactorSignMap_surjective S hS hodd)) v

/-- On a natural unit label, multiplying the local signs computes the Jacobi symbol
whose denominator is the product of the selected prime factors. -/
theorem factorSignProducts_label {L n : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    (hn : n.Coprime L) (T : Finset S) :
    ((∏ a ∈ T, primeFactorSignMap S hS (ZMod.unitOfCoprime n hn) a : ℤˣ) : ℤ) =
      jacobiSym (n : ℤ) (∏ a ∈ T, a.val) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, jacobiSym.one_right, Units.val_one]
  | insert a T ha ih =>
    have hnz (b : S) := (Nat.prime_of_mem_primeFactors (hS b.property)).ne_zero
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih, primeFactorSignMap_label,
      jacobiSym.mul_right' _ (hnz a) (Finset.prod_ne_zero_iff.mpr fun b _ => hnz b),
      jacobiSym.legendreSym.to_jacobiSym]

/-- Common signatures on square-class generators determine all odd seed-product coordinates
for candidate primes congruent to three modulo four. -/
theorem factorSignProducts_eq_of_signature {L p q : ℕ} (S : Finset ℕ) (hS : S ⊆ L.primeFactors)
    {κ : Type*} (s : κ → Finset S) (hodd : ∀ a ∈ S, a ≠ 2)
    (hp : p.Prime) (hq : q.Prime) (hpL : p.Coprime L) (hqL : q.Coprime L)
    (hp₄ : p % 4 = 3) (hq₄ : q % 4 = 3) {V W : Finset ℕ} (hVW : V ⊆ W)
    (hgen : GeneratesSquareClasses V W) (hpW : ∀ b ∈ W, ¬p ∣ b) (hqW : ∀ b ∈ W, ¬q ∣ b)
    (hw : ∀ i, (∏ a ∈ s i, a.val) ∈ W)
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
  exact Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun a _ =>
    (Nat.prime_of_mem_primeFactors (hS a.property)).odd_of_ne_two (hodd a.val a.property)

end PseudoPrime.PrimeTest.MillerRabin.AGP
