/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.DivisorReciprocal
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries

/-! # Reciprocal sums over squarefree products of selected primes -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On subsets of primes with product at most `R`, the total product of
`k/p` is at most `(1 + log R)^k`. The squarefree product is injective
on the prime subsets and has precisely those primes as factors. -/
public theorem prime_subset_harmonic_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {R : ℕ} (hR : 1 ≤ R)
    (k : ℕ) :
    (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ p ∈ S, (k : ℝ) / p) ≤ (1 + Real.log R) ^ k := by
  classical
  let T := P.powerset.filter fun S ↦ (∏ p ∈ S, p) ≤ R
  let n (S : Finset ℕ) := ∏ p ∈ S, p
  have hf (S : Finset ℕ) (hS : S ∈ T) : (n S).primeFactors = S :=
    Nat.primeFactors_prod fun p hp ↦ hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)
  have hinj : Set.InjOn n (↑T : Set (Finset ℕ)) := by
    intro S hS U hU h
    rw [← hf S hS, ← hf U hU, h]
  have hmem : T.image n ⊆ Finset.Icc 1 R := by
    refine Finset.image_subset_iff.mpr fun S hS ↦ ?_
    obtain ⟨hS, hcut⟩ := Finset.mem_filter.mp hS
    exact
      Finset.mem_Icc.mpr
        ⟨Finset.prod_pos fun p hp ↦ (hP p (Finset.mem_powerset.mp hS hp)).pos, hcut⟩
  change (∑ S ∈ T, ∏ p ∈ S, (k : ℝ) / p) ≤ _
  calc
    _ = ∑ S ∈ T, (k : ℝ) ^ (n S).primeFactors.card / n S := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.prod_div_distrib, Finset.prod_const, hf S hS]
      change _ = (k : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)
      rw [Nat.cast_prod]
    _ = ∑ q ∈ T.image n, (k : ℝ) ^ q.primeFactors.card / q :=
      (Finset.sum_image (f := fun q : ℕ ↦ (k : ℝ) ^ q.primeFactors.card / q) hinj).symm
    _ ≤ _ := prime_factor_weight_recip_sum_le hR hmem k

/-- Distribute a product of two nonnegative weights over a cutoff set of
prime subsets. The two resulting subsets can be summed independently
after dropping the disjointness constraint and the cutoff on their union.
The latter cutoff is retained on one of the two subsets. -/
public theorem prime_subset_split_le (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (R : ℕ) (v w : ℕ → ℝ)
    (hv : ∀ p ∈ P, 0 ≤ v p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ p ∈ S, (v p + w p)) ≤
      (∑ U ∈ P.powerset, ∏ p ∈ U, v p) *
        (∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R, ∏ p ∈ V, w p) := by
  classical
  let T := P.powerset.filter fun S ↦ (∏ p ∈ S, p) ≤ R
  let U := T.sigma fun S ↦ S.powerset
  let f (x : Sigma (fun _ : Finset ℕ ↦ Finset ℕ)) := (x.2, x.1 \ x.2)
  let g (x : Finset ℕ × Finset ℕ) := (∏ p ∈ x.1, v p) * ∏ p ∈ x.2, w p
  have hinj : Set.InjOn f (↑U : Set (Sigma fun _ : Finset ℕ ↦ Finset ℕ)) := by
    rintro ⟨S, A⟩ hx ⟨S', A'⟩ hy h
    have hA : A = A' := congrArg Prod.fst h
    have hB : S \ A = S' \ A' := congrArg Prod.snd h
    have hS : S = S' := by
      have h1 : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).2
      have h2 : A' ⊆ S' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hy).2
      exact
        (Finset.union_sdiff_of_subset h1).symm.trans
          ((congrArg₂ (· ∪ ·) hA hB).trans (Finset.union_sdiff_of_subset h2))
    cases hS
    cases hA
    rfl
  have hsubset : U.image f ⊆ P.powerset ×ˢ T := by
    refine Finset.image_subset_iff.mpr ?_
    rintro ⟨S, A⟩ hx
    obtain ⟨hS, hA⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hSP, hcut⟩ := Finset.mem_filter.mp hS
    have hSP' := Finset.mem_powerset.mp hSP
    have hsd : S \ A ⊆ S := Finset.sdiff_subset
    have hspos := Finset.prod_pos (fun p hp ↦ hP p (hSP' hp))
    exact
      Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans hSP'),
          Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hsd.trans hSP'),
              (Nat.le_of_dvd hspos (Finset.prod_dvd_prod_of_subset _ _ _ hsd)).trans hcut⟩⟩
  change (∑ S ∈ T, ∏ p ∈ S, (v p + w p)) ≤ _
  simp only [Finset.prod_add]
  rw [Finset.sum_sigma', ← Finset.sum_image (f := g) hinj, Finset.sum_mul_sum, ←
    Finset.sum_product']
  exact
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x hx _ ↦
      mul_nonneg
        (Finset.prod_nonneg fun p hp ↦
          hv p (Finset.mem_powerset.mp (Finset.mem_product.mp hx).1 hp))
        (Finset.prod_nonneg fun p hp ↦
          hw p (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1 hp))

/-- A summable nonnegative correction at each prime only costs a constant
in the reciprocal sum. The corrected factors retain the power `k` of
the harmonic logarithm, without adding logarithms for the correction. -/
public theorem prime_subset_corrected_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {R : ℕ} (hR : 1 ≤ R)
    (k : ℕ) (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) (hs : Summable v) :
    (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ p ∈ S, ((k : ℝ) / p + v p)) ≤
      Real.exp (∑' p, v p) * (1 + Real.log R) ^ k := by
  have hleft : (∑ U ∈ P.powerset, ∏ p ∈ U, v p) ≤ Real.exp (∑' p, v p) := by
    rw [← Finset.prod_add_one]
    calc
      _ ≤ ∏ p ∈ P, Real.exp (v p) :=
        Finset.prod_le_prod₀ (fun p _ ↦ add_nonneg (hv p) zero_le_one)
          (fun p _ ↦ Real.add_one_le_exp (v p))
      _ ≤ _ := by
        rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun p _ ↦ hv p))
  simp only [add_comm (_ / _) (v _)]
  exact
    (prime_subset_split_le P (fun p hp ↦ (hP p hp).pos) R v (fun p ↦ (k : ℝ) / p) (fun p _ ↦ hv p)
          (fun p _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg p))).trans
      (mul_le_mul hleft (prime_subset_harmonic_le P hP hR k)
        (Finset.sum_nonneg fun _ _ ↦
          Finset.prod_nonneg fun p _ ↦ div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg p))
        (Real.exp_nonneg _))

/-- A marked prime can be summed separately by removing it from its
prime subset. Dropping the constraint that it is absent from the remainder
only increases the sum for nonnegative weights. -/
public theorem prime_subset_marked_le (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (R : ℕ) (v w : ℕ → ℝ)
    (hv : ∀ p ∈ P, 0 ≤ v p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∑ p ∈ S, v p * ∏ q ∈ S.erase p, w q) ≤
      (∑ p ∈ P, v p) * (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ q ∈ S, w q) := by
  classical
  let T := P.powerset.filter fun S ↦ (∏ p ∈ S, p) ≤ R
  let U := T.sigma fun S ↦ S
  let f (x : Sigma (fun _ : Finset ℕ ↦ ℕ)) := (x.2, x.1.erase x.2)
  let g (x : ℕ × Finset ℕ) := v x.1 * ∏ q ∈ x.2, w q
  have hinj : Set.InjOn f (↑U : Set (Sigma fun _ : Finset ℕ ↦ ℕ)) := by
    rintro ⟨S, p⟩ hx ⟨S', p'⟩ hy h
    have hp : p = p' := congrArg Prod.fst h
    have ht : S.erase p = S'.erase p' := congrArg Prod.snd h
    have hS : S = S' := by
      have h1 : p ∈ S := (Finset.mem_sigma.mp hx).2
      have h2 : p' ∈ S' := (Finset.mem_sigma.mp hy).2
      exact
        (Finset.insert_erase h1).symm.trans
          ((congrArg₂ insert hp ht).trans (Finset.insert_erase h2))
    cases hS
    cases hp
    rfl
  have hsubset : U.image f ⊆ P ×ˢ T := by
    refine Finset.image_subset_iff.mpr ?_
    rintro ⟨S, p⟩ hx
    obtain ⟨hS, hp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hSP, hcut⟩ := Finset.mem_filter.mp hS
    have hSP' := Finset.mem_powerset.mp hSP
    have hsd : S.erase p ⊆ S := Finset.erase_subset _ _
    have hspos := Finset.prod_pos (fun q hq ↦ hP q (hSP' hq))
    exact
      Finset.mem_product.mpr
        ⟨hSP' hp,
          Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hsd.trans hSP'),
              (Nat.le_of_dvd hspos (Finset.prod_dvd_prod_of_subset _ _ _ hsd)).trans hcut⟩⟩
  change (∑ S ∈ T, ∑ p ∈ S, v p * ∏ q ∈ S.erase p, w q) ≤ _
  rw [Finset.sum_sigma', ← Finset.sum_image (f := g) hinj, Finset.sum_mul_sum, ←
    Finset.sum_product']
  exact
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun x hx _ ↦
      mul_nonneg (hv x.1 (Finset.mem_product.mp hx).1)
        (Finset.prod_nonneg fun q hq ↦
          hw q (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1 hq))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
