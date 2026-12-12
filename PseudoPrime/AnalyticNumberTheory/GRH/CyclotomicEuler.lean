/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.FromERH
public import PseudoPrime.AnalyticNumberTheory.NumberField.CyclotomicPrimeNorm
import PseudoPrime.NumberTheory.UnramifiedCharacterReduction
import PseudoPrime.NumberTheory.CharacterEvaluation
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.QuotientGroup

/-! # Reduction of cyclotomic zeta factorization to rational Euler factors -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.GRH

/-- The rational Euler factor of the product of the primitive L-functions indexed by the
characters modulo `q`. Primitive characters in the factors retain the correct local terms
even when the rational prime divides `q`. -/
noncomputable def cyclotomicDirichletEulerFactor (q : ℕ) [NeZero q] (p : Nat.Primes) (s : ℂ) : ℂ :=
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  Finset.univ.prod fun χ : DirichletCharacter ℂ q ↦
    (1 - χ.primitiveCharacter (p.val : ZMod χ.conductor) * (p.val : ℂ) ^ (-s))⁻¹

/-- Finite multiplication commutes with a convergent product over rational primes. -/
private theorem hasProd_finset_over_primes {ι : Type} (t : Finset ι) (f : ι → Nat.Primes → ℂ)
    (a : ι → ℂ) (hf : ∀ i ∈ t, HasProd (f i) (a i)) :
    HasProd (fun p ↦ t.prod (fun i ↦ f i p)) (t.prod a) := by
  classical
    induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using (hasProd_one : HasProd (fun _ : Nat.Primes ↦ (1 : ℂ)) 1)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The product of primitive Dirichlet L-functions has the rational Euler factors given
by `cyclotomicDirichletEulerFactor` throughout the half-plane of absolute convergence. -/
theorem hasProd_cyclotomicDirichlet (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p ↦ cyclotomicDirichletEulerFactor q p s) (cyclotomicDirichletProduct q s) := by
  unfold cyclotomicDirichletEulerFactor cyclotomicDirichletProduct
  apply hasProd_finset_over_primes
  intro χ _
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact DirichletCharacter.LSeries_eulerProduct_hasProd χ.primitiveCharacter hs

/-- At a rational prime, only the primitive characters whose conductors are coprime to
that prime contribute a nontrivial factor. They are precisely the characters coming from
the prime-to-`p` part of the level. -/
theorem cyclotomicDirichletEulerFactor_ordCompl (q : ℕ) [NeZero q] (p : Nat.Primes) (s : ℂ) :
    letI := Fintype.ofFinite (DirichletCharacter ℂ (q / p.val ^ q.factorization p.val))
    cyclotomicDirichletEulerFactor q p s =
      Finset.univ.prod
        (fun ψ : DirichletCharacter ℂ (q / p.val ^ q.factorization p.val) ↦
          (1 - ψ (p.val : ZMod (q / p.val ^ q.factorization p.val)) * (p.val : ℂ) ^ (-s))⁻¹) := by
  classical
  let m := q / p.val ^ q.factorization p.val
  let _ : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne q)).ne'⟩
  let _ := Fintype.ofFinite (DirichletCharacter ℂ m)
  let _ := Fintype.ofFinite (DirichletCharacter ℂ q)
  let c := DirichletCharacter.changeLevel (R := ℂ) (Nat.ordCompl_dvd q p.val)
  let A := Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ Nat.Coprime p.val χ.conductor)
  let f := fun χ : DirichletCharacter ℂ q ↦ (1 - χ.primitiveCharacter p.val * (p.val : ℂ) ^ (-s))⁻¹
  change Finset.univ.prod f = _
  have hA : A.prod f = Finset.univ.prod f := by
    refine Finset.prod_subset (Finset.subset_univ A) fun χ _ hχ ↦ ?_
    have hc : ¬Nat.Coprime p.val χ.conductor := fun hc ↦
      hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hz :=
      MulChar.map_nonunit χ.primitiveCharacter
        (mt (ZMod.isUnit_iff_coprime p.val χ.conductor).mp hc)
    change (1 - χ.primitiveCharacter p.val * (p.val : ℂ) ^ (-s))⁻¹ = 1
    rw [hz, zero_mul, sub_zero, inv_one]
  rw [← hA]
  have himage : Finset.univ.image c = A := by
    ext χ
    change χ ∈ Finset.univ.image c ↔ χ ∈ Finset.univ.filter _
    rw [Finset.mem_filter]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change χ ∈ c.range ↔ Nat.Coprime p.val χ.conductor
    rw [PseudoPrime.NumberTheory.range_changeLevel_ordCompl p.property]
    rfl
  rw [← himage,
    Finset.prod_image
      (fun _ _ _ _ h ↦ DirichletCharacter.changeLevel_injective (Nat.ordCompl_dvd q p.val) h)]
  apply Finset.prod_congr rfl
  intro ψ _
  have h₁ :=
    DirichletCharacter.primitiveCharacter_changeLevel_apply (Nat.ordCompl_dvd q p.val) ψ (p.val : ℤ)
  have h₂ :=
    ψ.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_ordCompl p.property (NeZero.ne q)))
  have hval : (c ψ).primitiveCharacter p.val = ψ p.val := by
    simpa only [Int.cast_natCast] using h₁.trans h₂
  change (1 - (c ψ).primitiveCharacter p.val * (p.val : ℂ) ^ (-s))⁻¹ = _
  rw [hval]

/-- Equality of the Dedekind and Dirichlet rational Euler factors on the half-plane of
convergence. This local comparison is the arithmetic input still needed for transfer. -/
def CyclotomicEulerFactorsAgree : Prop :=
  ∀ (q : ℕ) [NeZero q] (p : Nat.Primes) (s : ℂ),
    1 < s.re →
      NumberField.cyclotomicLocalEulerFactor q p.val s = cyclotomicDirichletEulerFactor q p s

/-- Matching each rational Euler factor gives the cyclotomic zeta factorization by
uniqueness of the convergent Euler product. -/
theorem cyclotomicFactorization_of_euler (h : CyclotomicEulerFactorsAgree) :
    CyclotomicZetaFactorization := by
  intro q _ s hs
  exact
    ((NumberField.hasProd_cyclotomicZeta q hs).congr_fun (fun p ↦ (h q p s hs).symm)).unique
      (hasProd_cyclotomicDirichlet q hs)

/-- The equality of the rational Euler factors suffices to transfer ERH to Dirichlet GRH. -/
theorem grh_of_erh_of_euler_factors (h : NumberField.ExtendedRiemannHypothesis)
    (hEuler : CyclotomicEulerFactorsAgree) : GeneralizedRiemannHypothesis :=
  grh_of_erh_of_cyclotomic h (cyclotomicFactorization_of_euler hEuler)

/-- The inverse linear factors at a unit multiply to a cyclic factor with an exponent
given by the index of the cyclic subgroup generated by the unit. -/
private theorem prod_dirichlet_linear_inv (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) (z : ℂ) :
    letI := Fintype.ofFinite (DirichletCharacter ℂ m)
    Finset.univ.prod (fun χ : DirichletCharacter ℂ m ↦ (1 - χ u.val * z)⁻¹) =
      ((1 - z ^ orderOf u)⁻¹) ^ Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers u) := by
  classical
  let _ := Fintype.ofFinite (DirichletCharacter ℂ m)
  let _ := Fintype.ofFinite ((ZMod m)ˣ →* ℂˣ)
  let e := (MulChar.equivToUnitHom (R := ZMod m) (R' := ℂ))
  have h :=
    Fintype.prod_equiv e (fun χ ↦ 1 - χ u.val * z) (fun ψ ↦ 1 - (ψ u : ℂ) * z)
      (fun χ ↦ by
        change 1 - χ u.val * z = 1 - (χ.toUnitHom u : ℂ) * z
        rw [MulChar.coe_toUnitHom])
  rw [Finset.prod_inv_distrib, h, NumberTheory.prod_character_linear, inv_pow]

/-- Removing the `p`-power from the level leaves exactly the unit group contributing to the
Euler factor at `p`. The order of `p` in that group is its cyclotomic residue degree. -/
private theorem cyclotomic_dirichlet_factor_index (q : ℕ) [NeZero q] (p : Nat.Primes) (s : ℂ) :
    let m := q / p.val ^ q.factorization p.val
    let u := ZMod.unitOfCoprime p.val (Nat.coprime_ordCompl p.property (NeZero.ne q))
    cyclotomicDirichletEulerFactor q p s =
      ((1 - ((p.val ^ orderOf (p.val : ZMod m) : ℕ) : ℂ) ^ (-s))⁻¹) ^
        Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers u) := by
  let m := q / p.val ^ q.factorization p.val
  let _ : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne q)).ne'⟩
  let u := ZMod.unitOfCoprime p.val (Nat.coprime_ordCompl p.property (NeZero.ne q))
  change
    _ =
      ((1 - ((p.val ^ orderOf (p.val : ZMod m) : ℕ) : ℂ) ^ (-s))⁻¹) ^
        Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers u)
  rw [cyclotomicDirichletEulerFactor_ordCompl]
  have hu : u.val = (p.val : ZMod m) := ZMod.coe_unitOfCoprime _ _
  rw [← hu, prod_dirichlet_linear_inv]
  have hord : orderOf u.val = orderOf u :=
    orderOf_injective (Units.coeHom (ZMod m)) Units.val_injective u
  have hpow : ((p.val ^ orderOf u.val : ℕ) : ℂ) ^ (-s) = ((p.val : ℂ) ^ (-s)) ^ orderOf u := by
    rw [hord, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  exact congrArg (fun w : ℂ ↦ (1 - w)⁻¹ ^ Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers u)) hpow.symm

/-- The number of prime ideals over a rational prime in a cyclotomic field equals the
index of the cyclic subgroup generated by that prime modulo the prime-to-`p` level. -/
private theorem cyclotomic_prime_count_eq_index (q : ℕ) [NeZero q] (p : Nat.Primes) :
    let m := q / p.val ^ q.factorization p.val
    let u := ZMod.unitOfCoprime p.val (Nat.coprime_ordCompl p.property (NeZero.ne q))
    ((Ideal.span {(p.val : ℤ)}).primesOver
          (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard =
      Nat.card ((ZMod m)ˣ ⧸ Subgroup.zpowers u) := by
  let m := q / p.val ^ q.factorization p.val
  let u := ZMod.unitOfCoprime p.val (Nat.coprime_ordCompl p.property (NeZero.ne q))
  let _ : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne q)).ne'⟩
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hu : orderOf u = orderOf (p.val : ZMod m) :=
    (orderOf_injective (Units.coeHom (ZMod m)) Units.val_injective u).symm
  have hi := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers u)
  rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hu] at hi
  have hc :
    ((Ideal.span {(p.val : ℤ)}).primesOver
            (NumberField.RingOfIntegers (CyclotomicField q ℚ))).ncard *
        orderOf (p.val : ZMod m) =
      m.totient := by
    by_cases hpq : p.val ∣ q
    · have hne := (Nat.Prime.factorization_pos_of_dvd p.property (NeZero.ne q) hpq).ne'
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hq : q = p.val ^ (k + 1) * m :=
        (Nat.ordProj_mul_ordCompl_eq_self q p.val).symm.trans
          (congrArg (fun n : ℕ ↦ p.val ^ n * m) hk)
      exact
        NumberField.cyclotomic_prime_count_ramified q p.val m k hq
          (Nat.not_dvd_ordCompl p.property (NeZero.ne q))
    · have hm : m = q := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q p.property).mpr (Or.inr hpq)
      rw [hm]
      exact NumberField.cyclotomic_prime_count_unramified q p.val hpq
  exact Nat.mul_right_cancel (hu ▸ orderOf_pos u) (hc.trans hi)

/-- The rational Euler factors on the two sides of cyclotomic zeta factorization agree.
At a ramified prime only the characters from the prime-to-`p` level contribute. -/
theorem cyclotomicEulerFactorsAgree : CyclotomicEulerFactorsAgree := by
  intro q _ p s _
  let m := q / p.val ^ q.factorization p.val
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [cyclotomic_dirichlet_factor_index, ← cyclotomic_prime_count_eq_index]
  by_cases hpq : p.val ∣ q
  · have hne := (Nat.Prime.factorization_pos_of_dvd p.property (NeZero.ne q) hpq).ne'
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hq : q = p.val ^ (k + 1) * m :=
      (Nat.ordProj_mul_ordCompl_eq_self q p.val).symm.trans
        (congrArg (fun n : ℕ ↦ p.val ^ n * m) hk)
    exact
      NumberField.cyclotomic_local_factor_ramified q p.val m k hq
        (Nat.not_dvd_ordCompl p.property (NeZero.ne q)) s
  · have hm : m = q := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q p.property).mpr (Or.inr hpq)
    change _ = ((1 - ((p.val ^ orderOf (p.val : ZMod m) : ℕ) : ℂ) ^ (-s))⁻¹) ^ _
    rw [hm]
    exact NumberField.cyclotomic_local_factor_unramified q p.val hpq s

/-- On the half-plane of convergence, cyclotomic Dedekind zeta is the product of the
primitive Dirichlet L-functions indexed by the characters modulo its level. -/
theorem cyclotomicZetaFactorization : CyclotomicZetaFactorization :=
  cyclotomicFactorization_of_euler cyclotomicEulerFactorsAgree

/-- The extended Riemann hypothesis for Dedekind zeta functions implies Dirichlet GRH.
Cyclotomic zeta factorization and holomorphic continuation transfer the zeros. -/
theorem grh_of_erh (h : NumberField.ExtendedRiemannHypothesis) : GeneralizedRiemannHypothesis :=
  grh_of_erh_of_cyclotomic h cyclotomicZetaFactorization

end PseudoPrime.AnalyticNumberTheory.GRH
