/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveAssignment
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Profile movement in Selberg sieve moment rows -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The concrete Maynard profile is smooth on the unit cube. All its
coordinate denominators are at least one there. -/
private theorem maynard_profile_contDiffOn {ι : Type*} [Fintype ι] :
    ContDiffOn ℝ 1 (maynardProfile (ι := ι)) (Set.Icc 0 1 : Set (ι → ℝ)) := by
  let k := (Fintype.card ι : ℝ)
  let S : Set (ι → ℝ) := Set.Icc 0 1
  have hc : ContDiff ℝ 1 maynardCutoff :=
    maynard_cutoff_smooth.of_le (by decide)
  have hk : 0 ≤ k * Real.log k := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp only [k, h, Nat.cast_zero, zero_mul, le_refl]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr h))
  have hsum : ContDiff ℝ 1 (fun t : ι → ℝ ↦ ∑ i, t i) :=
    ContDiff.sum (f := fun i (t : ι → ℝ) ↦ t i)
      (fun i _ ↦ contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  have hprod :
      ContDiffOn ℝ 1 (fun t : ι → ℝ ↦ ∏ i,
        maynardCutoff (t i * Real.sqrt k) / (1 + k * Real.log k * t i)) S := by
    refine contDiffOn_prod (fun i _ ↦ ?_)
    have hi : ContDiff ℝ 1 (fun t : ι → ℝ ↦ t i) := contDiff_apply ℝ (fun _ : ι ↦ ℝ) i
    refine (hc.comp (hi.mul contDiff_const)).contDiffOn.div
      (contDiff_const.add (contDiff_const.mul hi)).contDiffOn ?_
    intro t ht
    exact (zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hk (ht.1 i)))).ne'
  exact (hc.comp hsum).contDiffOn.mul hprod

/-- On the unit cube the concrete Maynard profile has a Lipschitz constant
which depends only on the index type. Smoothness on the compact convex
cube gives a bound independent of the sieve scale and the affine forms. -/
public theorem maynard_profile_lipschitz {ι : Type*} [Fintype ι] :
    ∃ C : NNReal, LipschitzOnWith C (maynardProfile (ι := ι)) (Set.Icc 0 1 : Set (ι → ℝ)) :=
  maynard_profile_contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

/-- The logarithm of an assigned coordinate is the sum of the logarithms
of its assigned primes. -/
private theorem log_prime_assignment {ι : Type*} [DecidableEq ι] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (a : ↥P → ι) (i : ι) :
    Real.log (primeAssignmentTuple a i) =
      ∑ p : ↥P, if a p = i then Real.log p.val else 0 := by
  rw [primeAssignmentTuple, Nat.cast_prod, Real.log_prod]
  · rw [Finset.sum_filter, Finset.sum_coe_sort_eq_attach]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : a p = i
    · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
    · exact (ite_eq_right hp).trans (ite_eq_right hp).symm
  · exact fun p _ ↦ Nat.cast_ne_zero.mpr (hP p.val p.property).ne_zero

/-- Moving a prime of weight `log p` changes any one log coordinate
by at most that weight. Unchanged assignments cancel exactly. The
sup norm of the change therefore costs at most the sum over moved primes. -/
public theorem prime_assignment_log_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a b : ↥P → ι) :
    ‖(fun i ↦ Real.log (primeAssignmentTuple b i)) -
        (fun i ↦ Real.log (primeAssignmentTuple a i))‖ ≤
      ∑ p : ↥P, if a p = b p then 0 else Real.log p.val := by
  have hlog (p : ↥P) : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (hP p.val p.property).pos)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun p _ ↦ ?_))).mpr fun i ↦ ?_
  · split
    · exact le_rfl
    · exact hlog p
  · change |Real.log (primeAssignmentTuple b i) - Real.log (primeAssignmentTuple a i)| ≤ _
    rw [log_prime_assignment hP b, log_prime_assignment hP a, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    by_cases h : a p = b p
    · rw [ite_eq_left h, h, sub_self, abs_zero]
    · rw [ite_eq_right h]
      by_cases ha : a p = i <;> by_cases hb : b p = i
      · exact (h (ha.trans hb.symm)).elim
      · rw [ite_eq_right hb, ite_eq_left ha, zero_sub, abs_neg, abs_of_nonneg (hlog p)]
      · rw [ite_eq_left hb, ite_eq_right ha, sub_zero, abs_of_nonneg (hlog p)]
      · rw [ite_eq_right hb, ite_eq_right ha, sub_self, abs_zero]
        exact hlog p

/-- Sampling the profile at the normalized logarithms of the coordinates
of a divisor tuple. -/
@[expose] public noncomputable def maynardLogSample {ι : Type*} [Fintype ι]
    (R : ℕ) (r : ι → ℕ) : ℝ :=
  maynardProfile fun i ↦ Real.log (r i) / Real.log R

/-- For a positive cutoff above one, one constant controls the change in
the sampled profile on every prime assignment of a product at most the
cutoff. The cost of moving `p` is proportional to `log p / log R`. -/
public theorem maynard_sample_assignment_cost {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal, ∀ ⦃P : Finset ℕ⦄ (_hP : ∀ p ∈ P, p.Prime) {R : ℕ},
      1 < R → (∏ p ∈ P, p) ≤ R → ∀ a b : ↥P → ι,
      |maynardLogSample R (primeAssignmentTuple b) -
          maynardLogSample R (primeAssignmentTuple a)| ≤
        ∑ p : ↥P, if a p = b p then 0 else (C : ℝ) / Real.log R * Real.log p.val := by
  obtain ⟨C, hC⟩ := maynard_profile_lipschitz (ι := ι)
  refine ⟨C, fun P hP R hR hPR a b ↦ ?_⟩
  let t (a : ↥P → ι) (i : ι) := Real.log (primeAssignmentTuple a i) / Real.log R
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have ht (a : ↥P → ι) : t a ∈ (Set.Icc 0 1 : Set (ι → ℝ)) := by
    have hp : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp ↦ (hP p hp).pos
    have hd (i : ι) : primeAssignmentTuple a i ∣ ∏ p ∈ P, p :=
      (prime_assignment_prod a) ▸
        Finset.dvd_prod_of_mem (primeAssignmentTuple a) (Finset.mem_univ i)
    have h1 (i : ι) := Nat.pos_of_dvd_of_pos (hd i) hp
    exact ⟨fun i ↦ div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (h1 i))) hlog.le,
      fun i ↦ (div_le_one hlog).mpr (Real.log_le_log (Nat.cast_pos.mpr (h1 i))
        (Nat.cast_le.mpr ((Nat.le_of_dvd hp (hd i)).trans hPR)))⟩
  have hs (p : ↥P) : 0 ≤ (if a p = b p then (0 : ℝ) else Real.log p.val) := by
    split
    · exact le_rfl
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (hP p p.property).pos)
  have hdist : ‖t b - t a‖ ≤ (∑ p : ↥P, if a p = b p then 0 else Real.log p.val) /
      Real.log R := by
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (Finset.sum_nonneg fun p _ ↦ hs p) hlog.le)).mpr fun i ↦ ?_
    change |Real.log (primeAssignmentTuple b i) / Real.log R -
      Real.log (primeAssignmentTuple a i) / Real.log R| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hlog]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm
      ((fun i ↦ Real.log (primeAssignmentTuple b i)) -
        (fun i ↦ Real.log (primeAssignmentTuple a i))) i).trans
          (prime_assignment_log_dist hP a b)) hlog.le
  change |maynardProfile (t b) - maynardProfile (t a)| ≤ _
  calc
    _ ≤ (C : ℝ) * ‖t b - t a‖ := lipschitzOnWith_iff_norm_sub_le.mp hC (ht b) (ht a)
    _ ≤ (C : ℝ) * ((∑ p : ↥P, if a p = b p then 0 else Real.log p.val) / Real.log R) :=
      mul_le_mul_of_nonneg_left hdist C.coe_nonneg
    _ = _ := by
      rw [mul_div_left_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split
      · rw [zero_mul]
      · exact mul_comm _ _

/-- The concrete Maynard sample satisfies the moved-prime hypothesis of
the marked-row error estimate. The bound is uniform for all finite
eligible-coordinate sets and all products at most the cutoff. -/
public theorem maynard_sample_assignment_error {ι : Type*} [Fintype ι] :
    ∃ C : NNReal, ∀ ⦃P : Finset ℕ⦄ (_hP : ∀ p ∈ P, p.Prime) {R : ℕ},
      1 < R → (∏ p ∈ P, p) ≤ R → ∀ (J : ↥P → Finset ι) (a : ↥P → ι),
      (∀ p, a p ∈ J p) →
      |∑ b ∈ Fintype.piFinset J,
        (maynardLogSample R (primeAssignmentTuple b) -
          maynardLogSample R (primeAssignmentTuple a)) *
          ∏ p : ↥P, sieveAssignmentFactor p.val (a p) (b p)| ≤
        ∑ p : ↥P, ((C : ℝ) / Real.log R * Real.log p.val) * (((J p).card - 1 : ℝ) *
          ∏ q ∈ Finset.univ.erase p, ((q.val : ℝ) + (J q).card - 2)) := by
  classical
  obtain ⟨C, hC⟩ := maynard_sample_assignment_cost (ι := ι)
  refine ⟨C, fun P hP R hR hPR J a ha ↦ ?_⟩
  exact sieve_assignment_profile_error J Subtype.val a ha
    (fun p ↦ (hP p.val p.property).pos)
    (fun b ↦ maynardLogSample R (primeAssignmentTuple b))
    (fun p ↦ (C : ℝ) / Real.log R * Real.log p.val)
    (fun b _ ↦ hC hP hR hPR a b)

/-- The error from freezing the sampled profile in an actual fixed-product
row of the affine moment. The marked cost is `C log p / log R`, and the
multiplicities are the actual counts of root residues. -/
public theorem maynard_sample_fibre_error {ι : Type*} [Fintype ι] :
    ∃ C : NNReal, ∀ ⦃A B r : ι → ℕ⦄ ⦃W R : ℕ⦄,
      (∀ i, (A i).Coprime (B i)) → 1 < R → r ∈ maynardAffineInput A B W R →
      let n := ∏ i, r i
      let ω := affineSieveRootCount Finset.univ A B
      |∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n,
        (maynardLogSample R s - maynardLogSample R r) *
          ∏ p ∈ n.primeFactors, maynardPrimeRow r s p| ≤
        ∑ p ∈ n.primeFactors, ((C : ℝ) / Real.log R * Real.log p) * (((ω p : ℝ) - 1) *
          ∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2)) := by
  classical
  obtain ⟨C, hC⟩ := maynard_sample_assignment_error (ι := ι)
  refine ⟨C, fun A B r W R hAB hR hr ↦ ?_⟩
  intro n ω
  have hdata := (Finset.mem_filter.mp hr).2
  obtain ⟨hn, hnR, hp, hW⟩ := hdata
  have hw : W.Coprime n := Nat.coprime_prod_right_iff.mpr fun i _ ↦ (hW i).1
  have hP (p : ℕ) (hp' : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp hp').1
  obtain ⟨a, ha, har⟩ := maynard_input_assignment hr (n := n) hn rfl
  rw [sum_maynard_product_fibre A B hAB hn hnR hw hp]
  let J (p : ↥n.primeFactors) := sievePrimeChoices Finset.univ A B p.val
  have hk (b : ↥n.primeFactors → ι) :
      (∏ p ∈ n.primeFactors, maynardPrimeRow r (primeAssignmentTuple b) p) =
        ∏ p : ↥n.primeFactors, sieveAssignmentFactor p.val (a p) (b p) := by
    have hb : Squarefree (∏ i, primeAssignmentTuple b i) := by
      rw [prime_assignment_prod b, Nat.prod_primeFactors_of_squarefree hn]
      exact hn
    rw [← Finset.prod_coe_sort n.primeFactors (maynardPrimeRow r (primeAssignmentTuple b))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpa : p.val ∈ (r (a p)).primeFactors := har ▸
      (prime_assignment_mem_factors a hP).mpr ⟨p.property, rfl⟩
    have hpb := (prime_assignment_mem_factors b hP (i := b p)).mpr ⟨p.property, rfl⟩
    rw [maynardPrimeRow, tuple_prime_coordinate_eq hn hpa, tuple_prime_coordinate_eq hb hpb]
  have hsum := hC hP hR ((Nat.prod_primeFactors_of_squarefree hn).trans_le hnR) J a ha
  have hj (p : ↥n.primeFactors) : (J p).card = ω p.val :=
    sieve_prime_choices_card Finset.univ A B (hP p.val p.property) (fun i _ ↦ hAB i)
  have hindex (p : ↥n.primeFactors) :
      (∏ q ∈ Finset.univ.erase p, ((q.val : ℝ) + ω q.val - 2)) =
        ∏ q ∈ n.primeFactors.erase p.val, ((q : ℝ) + ω q - 2) := by
    refine Finset.prod_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.property⟩
    · obtain ⟨hq', hq⟩ := Finset.mem_erase.mp hq
      exact ⟨⟨q, hq⟩, Finset.mem_erase.mpr ⟨fun h ↦ hq' (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
  simp only [har, hj, hindex] at hsum
  simp only [hk]
  rw [← Finset.sum_coe_sort n.primeFactors (fun p : ℕ ↦
    ((C : ℝ) / Real.log R * Real.log p) * (((ω p : ℝ) - 1) *
      ∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2)))]
  exact hsum

/-- Distinct products have zero row kernel. Their squarefree prime
supports differ, so the sum has a vanishing one-prime factor. -/
private theorem maynard_prime_row_product_zero {ι : Type*} [Fintype ι]
    {r s : ι → ℕ} (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i))
    (h : (∏ i, r i) ≠ ∏ i, s i) :
    ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors, maynardPrimeRow r s p = 0 := by
  classical
  simp only [← maynard_prime_row_eq r s, ← sum_selected_prime_pairs_finset hr hs]
  exact sum_selected_prime_pairs_zero hr hs (fun h' ↦ h
    ((Nat.prod_primeFactors_of_squarefree hr).symm.trans
      (h' ▸ Nat.prod_primeFactors_of_squarefree hs)))

/-- Express the concrete all-parameter main term through the rows with
equal total product. Both coefficient denominators on such a row agree. -/
public theorem maynard_param_main_rows {ι : Type*} [Fintype ι]
    (A B : ι → ℕ) (W v R Y : ℕ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y := maynardLogSample R
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
      ((tuplePairRoot Finset.univ A B d e W v).elim 0
        (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S, ((Y : ℝ) / W) * (y r / (sieveLocalDenom ω (∏ i, r i) : ℝ) ^ 2) *
        ∑ s ∈ S with (∏ i, s i) = (∏ i, r i), y s *
          ∏ p ∈ (∏ i, r i).primeFactors, maynardPrimeRow r s p := by
  classical
  intro S D coeff y ω
  rw [maynard_param_main_euler_prod A B W v R Y]
  simp only [maynard_prime_row_eq]
  have hs (r : ι → ℕ) (hr : r ∈ S) : Squarefree (∏ i, r i) :=
    (Finset.mem_filter.mp hr).2.1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs' ↦ ?_
  by_cases h : (∏ i, s i) = ∏ i, r i
  · rw [ite_eq_left h, h, Finset.union_self]
    change y r / (sieveLocalDenom ω (∏ i, r i) : ℝ) *
        (y s / (sieveLocalDenom ω (∏ i, r i) : ℝ) * ((Y : ℝ) / W *
          ∏ p ∈ (∏ i, r i).primeFactors, maynardPrimeRow r s p)) = _
    simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  · rw [ite_eq_right h, maynard_prime_row_product_zero (hs r hr) (hs s hs') (Ne.symm h)]
    simp only [mul_zero]

end PseudoPrime.AnalyticNumberTheory.AGP
