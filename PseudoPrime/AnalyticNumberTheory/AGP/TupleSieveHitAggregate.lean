/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitVariation
import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveRemainder
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeSubsetReciprocal
import PseudoPrime.NumberTheory.PrimeProducts
import Mathlib.Analysis.PSeries

/-! # Summing the error in the frozen Maynard prime-hit profile -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Bound the sum of the movement costs over squarefree omitted products up to
`R`. The unmarked factors have one harmonic reciprocal per prime. At the
marked prime, the square-reciprocal cost is summable, and only divisors of
`D` require the additional logarithmic reciprocal sum. -/
private theorem maynard_hit_omitted_sets_le (k : ℕ) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (P : Finset ℕ) (D R : ℕ),
          (∀ p ∈ P, p.Prime) →
            1 ≤ R →
            (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R,
                ∑ p ∈ S,
                  (Real.log p * (if p ∣ D then 5 / (p : ℝ) else 4 * (k : ℝ) / (p : ℝ) ^ 2)) *
                    ∏ q ∈ S.erase p, (1 + 8 * (k : ℝ) / q) / (q : ℝ)) ≤
              C * (1 + ∑ p ∈ P with p ∣ D, Real.log p / (p : ℝ)) * (1 + Real.log R) := by
  let c (p : ℕ) := (8 * (k : ℝ)) * (1 / (p : ℝ) ^ 2)
  let a (p : ℕ) := (4 * (k : ℝ)) * (Real.log p / (p : ℝ) ^ 2)
  let b (p : ℕ) := Real.log p / (p : ℝ)
  have hc (p : ℕ) : 0 ≤ c p :=
    mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
      (div_nonneg zero_le_one (sq_nonneg _))
  have ha (p : ℕ) : 0 ≤ a p :=
    mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
      (div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _))
  have hb (p : ℕ) : 0 ≤ b p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  have hcs : Summable c := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  have has : Summable a := log_div_sq_summable.mul_left _
  let K := (∑' p, a p) + 5
  have hK : 0 ≤ K := add_nonneg (tsum_nonneg ha) (by norm_num only)
  refine ⟨K * Real.exp (∑' p, c p), mul_nonneg hK (Real.exp_nonneg _), ?_⟩
  intro P D R hP hR
  let v (p : ℕ) := Real.log p * (if p ∣ D then 5 / (p : ℝ) else 4 * (k : ℝ) / (p : ℝ) ^ 2)
  let w (p : ℕ) := (1 + 8 * (k : ℝ) / p) / (p : ℝ)
  have hv (p : ℕ) : 0 ≤ v p := by
    dsimp only [v]
    split
    · exact
        mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (by norm_num only) (Nat.cast_nonneg _))
    · exact
        mul_nonneg (Real.log_natCast_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hw (p : ℕ) : w p = 1 / (p : ℝ) + c p := by
    dsimp only [w, c]
    ring
  have hw₀ (p : ℕ) : 0 ≤ w p := by
    rw [hw]
    exact add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (hc p)
  let H := ∑ p ∈ P with p ∣ D, b p
  have hH : 0 ≤ H := Finset.sum_nonneg fun p _ ↦ hb p
  have hvsum : (∑ p ∈ P, v p) ≤ K * (1 + H) := by
    calc
      _ ≤ ∑ p ∈ P, (a p + if p ∣ D then 5 * b p else 0) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hp : p ∣ D
        · rw [ite_eq_left hp]
          have he : v p = 5 * b p := by
            dsimp only [v, b]; rw [ite_eq_left hp]; ring
          exact he.symm ▸ le_add_of_nonneg_left (ha p)
        · rw [ite_eq_right hp, add_zero]
          have he : v p = a p := by
            dsimp only [v, a]; rw [ite_eq_right hp]; ring
          exact he.le
      _ = (∑ p ∈ P, a p) + 5 * H := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]
      _ ≤ (∑' p, a p) + 5 * H := add_le_add (has.sum_le_tsum P (fun p _ ↦ ha p)) le_rfl
      _ ≤ _ := by
        have hmul : 0 ≤ (∑' p, a p) * H := mul_nonneg (tsum_nonneg ha) hH
        dsimp only [K]
        nlinarith only [hmul]
  have hm :
    (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ p ∈ S, w p) ≤
      Real.exp (∑' p, c p) * (1 + Real.log R) := by
    simp only [hw]
    simpa only [Nat.cast_one, pow_one] using Arithmetic.prime_subset_corrected_le P hP hR 1 c hc hcs
  calc
    _ ≤ (∑ p ∈ P, v p) * (∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ R, ∏ p ∈ S, w p) :=
      Arithmetic.prime_subset_marked_le P (fun p hp ↦ (hP p hp).pos) R v w (fun p _ ↦ hv p)
        (fun p _ ↦ hw₀ p)
    _ ≤ (K * (1 + H)) * (Real.exp (∑' p, c p) * (1 + Real.log R)) :=
      mul_le_mul hvsum hm (Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun p _ ↦ hw₀ p)
        (mul_nonneg hK (add_nonneg zero_le_one hH))
    _ = _ := by ring

/-- Factor out every retained prime from a marked movement sum. The
zero cost at retained primes leaves a marked sum over the omitted set. -/
private theorem hit_marked_split (V U : Finset ℕ) (hVU : Disjoint V U) (r w v : ℕ → ℝ) :
    (∑ p ∈ V ∪ U,
        (if p ∈ V then 0 else v p) * ∏ q ∈ (V ∪ U).erase p, (if q ∈ V then r q else w q)) =
      (∏ q ∈ V, r q) * ∑ p ∈ U, v p * ∏ q ∈ U.erase p, w q := by
  rw [Finset.sum_union hVU, Finset.mul_sum]
  have hzero :
    (∑ p ∈ V, (if p ∈ V then 0 else v p) * ∏ q ∈ (V ∪ U).erase p, (if q ∈ V then r q else w q)) =
      0 :=
    Finset.sum_eq_zero fun p hp ↦ by rw [ite_eq_left hp, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpV : p ∉ V := fun hpV ↦ Finset.disjoint_left.mp hVU hpV hp
  have hd : Disjoint V (U.erase p) := hVU.mono_right (Finset.erase_subset p U)
  have he : (V ∪ U).erase p = V ∪ U.erase p := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hne, h⟩
    · rintro (h | ⟨hne, h⟩)
      · exact ⟨fun hqp ↦ hpV (hqp ▸ h), Or.inl h⟩
      · exact ⟨hne, Or.inr h⟩
  rw [ite_eq_right hpV, he, Finset.prod_union hd]
  have hr : (∏ q ∈ V, (if q ∈ V then r q else w q)) = ∏ q ∈ V, r q :=
    Finset.prod_congr rfl fun q hq ↦ ite_eq_left hq
  have hw : (∏ q ∈ U.erase p, (if q ∈ V then r q else w q)) = ∏ q ∈ U.erase p, w q :=
    Finset.prod_congr rfl fun q hq ↦ ite_eq_right fun hqV ↦ Finset.disjoint_left.mp hd hqV hq
  rw [hr, hw, mul_left_comm]

/-- Rewrite a product over the subtype of a finite prime set with one
marked element erased as a product over the erased finite set. -/
public theorem prime_subtype_prod_erase (Q : Finset ℕ) (p : ↥Q) (f : ℕ → ℝ) :
    (∏ q ∈ Finset.univ.erase p, f q.val) = ∏ q ∈ Q.erase p.val, f q := by
  calc
    _ = ∏ q : ↥Q, (if q.val ≠ p.val then f q.val else 1) := by
      rw [← Finset.prod_filter]
      exact
        Finset.prod_congr
          ((Finset.filter_ne' _ _).symm.trans
            (Finset.filter_congr fun q _ ↦ by rw [ne_eq, ne_eq, Subtype.ext_iff]))
          fun _ _ ↦ rfl
    _ = _ := by
      rw [Finset.prod_coe_sort Q (fun q : ℕ ↦ if q ≠ p.val then f q else 1), ← Finset.prod_filter,
        Finset.filter_ne']

/-- Freezing an assignment on the union of disjoint prime sets multiplies
its retained coordinate at `m` by the entire omitted product. Every other
coordinate stays equal to the retained coordinate. This expresses the
frozen sample as a function of a single omitted product. -/
public theorem maynard_hit_freeze_coordinate {ι : Type*} [DecidableEq ι] (V U : Finset ℕ)
    (hVU : Disjoint V U) (m : ι) (a : ↥V → Option ι) (i : ι) :
    primeAssignmentTuple (fun p : ↥(V ∪ U) ↦ maynardHitFreeze m a p) i =
      primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i * (if m = i then ∏ p ∈ U, p else 1) := by
  classical
  let f (p : ℕ) :=
    if hp : p ∈ V then (if (a ⟨p, hp⟩).getD m = i then p else 1) else if m = i then p else 1
  have hv (p : ↥V) : f p.val = (if (a p).getD m = i then p.val else 1) := by
    dsimp only [f]
    rw [dite_eq_left p.property]
  have hu (p : ℕ) (hp : p ∈ U) : f p = (if m = i then p else 1) := by
    dsimp only [f]
    rw [dite_eq_right (fun h ↦ Finset.disjoint_left.mp hVU h hp)]
  have hf (p : ↥(V ∪ U)) : f p.val = (if maynardHitFreeze m a p = i then p.val else 1) := by
    by_cases hp : p.val ∈ V
    · rw [maynardHitFreeze, dite_eq_left hp]
      exact hv ⟨p.val, hp⟩
    · rw [maynardHitFreeze, dite_eq_right hp]
      exact hu p.val ((Finset.mem_union.mp p.property).resolve_left hp)
  have hleft :
    primeAssignmentTuple (fun p : ↥(V ∪ U) ↦ maynardHitFreeze m a p) i = ∏ p ∈ V ∪ U, f p := by
    simp only [primeAssignmentTuple, Finset.prod_filter, ← hf, Finset.prod_attach]
  have hright : primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i = ∏ p ∈ V, f p := by
    simp only [primeAssignmentTuple, Finset.prod_filter, ← hv, Finset.prod_attach]
  rw [hleft, hright, Finset.prod_union hVU]
  refine congrArg ((∏ p ∈ V, f p) * ·) ?_
  rw [Finset.prod_congr rfl hu]
  split
  · rfl
  · exact Finset.prod_const_one

/-- Sum the absolute errors of freezing the normalized prime-hit profile
over all omitted subsets for a fixed retained assignment. The cutoff for
the omitted product is divided by the retained product. The upper bound
keeps the retained local factors and a single logarithm for the omitted
mass, with the additional logarithmic reciprocal sum only at exceptional
primes. -/
public theorem maynard_hit_freeze_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι),
          (∀ i, (A i).Coprime (B i)) →
            ∀ {W R : ℕ} {P V : Finset ℕ},
              1 < R →
                (∀ p ∈ P, p.Prime ∧ W.Coprime p ∧ 2 * Fintype.card ι < p) →
                  V ⊆ P →
                    (∏ p ∈ V, p) ≤ R →
                      ∀ {a : ↥V → Option ι},
                        a ∈ maynardHitAssignments A B m V →
                          let ω := affineSieveRootCount Finset.univ A B
                          let D := affineRootBadProduct Finset.univ A B
                          let L := R / (∏ p ∈ V, p)
                          let T := ((P \ V).powerset).filter fun U ↦ (∏ p ∈ U, p) ≤ L
                          let n (U : Finset ℕ) := ∏ p ∈ V ∪ U, p
                          let S (U : Finset ℕ) :=
                            (maynardAffineInput A B W R).filter fun r ↦
                              (∏ i, r i) = n U ∧ maynardHitRestriction A B m V r = a
                          let g (U : Finset ℕ) (r : ι → ℕ) :=
                            maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω (n U) : ℝ)
                          let F := maynardLogSample (ι := ι) R
                          let freeze (U : Finset ℕ) (i : ι) :=
                            primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i *
                              (if m = i then ∏ p ∈ U, p else 1)
                          let retained (p : ℕ) :=
                            ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)
                          let omitted (U : Finset ℕ) :=
                            ∏ p ∈ U, if p ∣ A m then 0 else 1 / ((p : ℝ) - 1)
                          (∑ U ∈ T,
                              |(∑ r ∈ S U, g U r * F r) -
                                  ((∏ p ∈ V, retained p) * omitted U) * F (freeze U)|) ≤
                            C / Real.log R * (∏ p ∈ V, retained p) *
                              (1 + ∑ p ∈ P \ V with p ∣ D, Real.log p / (p : ℝ)) *
                              (1 + Real.log L) := by
  obtain ⟨C, hC⟩ := maynard_hit_normalized_freeze_le (ι := ι)
  obtain ⟨K, hK, hsum⟩ := maynard_hit_omitted_sets_le (Fintype.card ι)
  refine ⟨(C : ℝ) * K, mul_nonneg C.coe_nonneg hK, ?_⟩
  intro A B m hAB W R P V hR hP hV hVR a ha ω D L T n S g F freeze retained omitted
  let k := Fintype.card ι
  let w (q : ℕ) := (1 + 8 * (k : ℝ) / q) / (q : ℝ)
  let v (p : ℕ) := Real.log p * (if p ∣ D then 5 / (p : ℝ) else 4 * (k : ℝ) / (p : ℝ) ^ 2)
  let H (U : Finset ℕ) := ∑ p ∈ U, v p * ∏ q ∈ U.erase p, w q
  have hV₀ : 0 < ∏ p ∈ V, p := Finset.prod_pos fun p hp ↦ (hP p (hV hp)).1.pos
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hV₀).mpr (by rwa [one_mul])
  have hnonneg : 0 ≤ (C : ℝ) / Real.log R * ∏ p ∈ V, retained p := by
    refine
      mul_nonneg (div_nonneg C.coe_nonneg (Real.log_natCast_nonneg _))
        (Finset.prod_nonneg fun p hp ↦ ?_)
    obtain ⟨hp', _, hlarge⟩ := hP p (hV hp)
    have hω := affine_sieve_root_count_le Finset.univ A B hp' (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    have hlt : ω p < p := (hω.trans (Finset.card_univ.trans_le hk)).trans_lt hlarge
    exact
      div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))
  have hpoint (U : Finset ℕ) (hU : U ∈ T) :
    |(∑ r ∈ S U, g U r * F r) - ((∏ p ∈ V, retained p) * omitted U) * F (freeze U)| ≤
      ((C : ℝ) / Real.log R * ∏ p ∈ V, retained p) * H U := by
    obtain ⟨hUP, hcut⟩ := Finset.mem_filter.mp hU
    have hsub := Finset.mem_powerset.mp hUP
    have hd : Disjoint V U := Finset.disjoint_sdiff.mono_right hsub
    have hQ : V ∪ U ⊆ P := Finset.union_subset hV (hsub.trans Finset.sdiff_subset)
    have hdata :=
      NumberTheory.PrimeProducts.squarefree_prime_product_primeFactors (V ∪ U)
        (fun p hp ↦ (hP p (hQ hp)).1)
    have hfac : (n U).primeFactors = V ∪ U := hdata.2
    have hnR : n U ≤ R := by
      dsimp only [n]
      rw [Finset.prod_union hd, mul_comm]
      exact (Nat.le_div_iff_mul_le hV₀).mp hcut
    have hWN : W.Coprime (n U) := Nat.coprime_prod_right_iff.mpr fun p hp ↦ (hP p (hQ hp)).2.1
    obtain h :=
      hC A B m hAB hdata.1 hnR hWN hR (fun p hp ↦ (hP p (hQ (hfac ▸ hp))).2.2) (hfac.symm ▸ hQ)
        (hfac.symm ▸ Finset.subset_union_left) ha
    let M (q : ℕ) := if q ∈ V then retained q else w q
    let J (p : ℕ) := if p ∈ V then 0 else v p
    have he :
      (∑ p : ↥(n U).primeFactors, J p.val * ∏ q ∈ Finset.univ.erase p, M q.val) =
        (∏ p ∈ V, retained p) * H U := by
      simp only [prime_subtype_prod_erase]
      rw [Finset.sum_coe_sort (n U).primeFactors
          (fun p ↦ J p * ∏ q ∈ (n U).primeFactors.erase p, M q),
        hfac]
      exact hit_marked_split V U hd retained w v
    have he' :
      (C : ℝ) / Real.log R *
          (∑ p : ↥(n U).primeFactors, J p.val * ∏ q ∈ Finset.univ.erase p, M q.val) =
        ((C : ℝ) / Real.log R * ∏ p ∈ V, retained p) * H U := by
      rw [he, mul_assoc]
    have hm : (∑ r ∈ S U, g U r) = (∏ p ∈ V, retained p) * omitted U := by
      have h' :=
        maynard_hit_normalized_fibre A B m hAB hdata.1 hnR hWN
          (fun p hp ↦ (hP p (hQ (hfac ▸ hp))).2.2) (hfac.symm ▸ hQ)
          (hfac.symm ▸ Finset.subset_union_left) ha
      dsimp only at h'
      rwa [hdata.2, Finset.union_sdiff_cancel_left hd] at h'
    have hf :
      primeAssignmentTuple (fun p : ↥(n U).primeFactors ↦ maynardHitFreeze m a p) = freeze U := by
      funext i
      rw [hfac]
      exact maynard_hit_freeze_coordinate V U hd m a i
    rw [← hm, ← hf]
    exact he' ▸ h
  calc
    _ ≤ ∑ U ∈ T, ((C : ℝ) / Real.log R * ∏ p ∈ V, retained p) * H U := Finset.sum_le_sum hpoint
    _ ≤
        ((C : ℝ) / Real.log R * ∏ p ∈ V, retained p) *
          (K * (1 + ∑ p ∈ P \ V with p ∣ D, Real.log p / (p : ℝ)) * (1 + Real.log L)) :=
      by
      rw [← Finset.mul_sum]
      exact
        mul_le_mul_of_nonneg_left
          (hsum (P \ V) D L (fun p hp ↦ (hP p (Finset.mem_sdiff.mp hp).1).1) hL) hnonneg
    _ = _ := by ring

end PseudoPrime.AnalyticNumberTheory.AGP
