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

/-- The concrete Maynard profile is smooth on any compact box with
nonnegative coordinates. Its coordinate denominators are at least one. -/
private theorem maynard_profile_contDiffOn {ι : Type*} [Fintype ι] (B : ι → ℝ) :
    ContDiffOn ℝ 1 (maynardProfile (ι := ι)) (Set.Icc 0 B : Set (ι → ℝ)) := by
  let k := (Fintype.card ι : ℝ)
  let S : Set (ι → ℝ) := Set.Icc 0 B
  have hc : ContDiff ℝ 1 maynardCutoff := maynard_cutoff_smooth.of_le (by decide)
  have hk : 0 ≤ k * Real.log k := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp only [k, h, Nat.cast_zero, zero_mul, le_refl]
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr h))
  have hsum : ContDiff ℝ 1 (fun t : ι → ℝ ↦ ∑ i, t i) :=
    ContDiff.sum (f := fun i (t : ι → ℝ) ↦ t i) (fun i _ ↦ contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  have hprod :
    ContDiffOn ℝ 1
      (fun t : ι → ℝ ↦ ∏ i, maynardCutoff (t i * Real.sqrt k) / (1 + k * Real.log k * t i)) S := by
    refine contDiffOn_prod (fun i _ ↦ ?_)
    have hi : ContDiff ℝ 1 (fun t : ι → ℝ ↦ t i) := contDiff_apply ℝ (fun _ : ι ↦ ℝ) i
    refine
      (hc.comp (hi.mul contDiff_const)).contDiffOn.div
        (contDiff_const.add (contDiff_const.mul hi)).contDiffOn ?_
    intro t ht
    exact (zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hk (ht.1 i)))).ne'
  exact (hc.comp hsum).contDiffOn.mul hprod

/-- On the unit cube the concrete Maynard profile has a Lipschitz constant
which depends only on the index type. Smoothness on the compact convex
cube gives a bound independent of the sieve scale and the affine forms. -/
public theorem maynard_profile_lipschitz {ι : Type*} [Fintype ι] :
    ∃ C : NNReal, LipschitzOnWith C (maynardProfile (ι := ι)) (Set.Icc 0 1 : Set (ι → ℝ)) :=
  (maynard_profile_contDiffOn 1).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

/-- The logarithm of an assigned coordinate is the sum of the logarithms
of its assigned primes. -/
private theorem log_prime_assignment {ι : Type*} [DecidableEq ι] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (a : ↥P → ι) (i : ι) :
    Real.log (primeAssignmentTuple a i) = ∑ p : ↥P, if a p = i then Real.log p.val else 0 := by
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
public theorem prime_assignment_log_dist {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (a b : ↥P → ι) :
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
@[expose]
public noncomputable def maynardLogSample {ι : Type*} [Fintype ι] (R : ℕ) (r : ι → ℕ) : ℝ :=
  maynardProfile fun i ↦ Real.log (r i) / Real.log R

/-- For a positive cutoff above one, one constant controls the change in
the sampled profile on every prime assignment of a product at most the
cutoff. The cost of moving `p` is proportional to `log p / log R`. -/
public theorem maynard_sample_assignment_cost {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ ⦃P : Finset ℕ⦄ (_hP : ∀ p ∈ P, p.Prime) {R : ℕ},
        1 < R →
          (∏ p ∈ P, p) ≤ R →
          ∀ a b : ↥P → ι,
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
    exact
      ⟨fun i ↦ div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (h1 i))) hlog.le, fun i ↦
        (div_le_one hlog).mpr
          (Real.log_le_log (Nat.cast_pos.mpr (h1 i))
            (Nat.cast_le.mpr ((Nat.le_of_dvd hp (hd i)).trans hPR)))⟩
  have hs (p : ↥P) : 0 ≤ (if a p = b p then (0 : ℝ) else Real.log p.val) := by
    split
    · exact le_rfl
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (hP p p.property).pos)
  have hdist : ‖t b - t a‖ ≤ (∑ p : ↥P, if a p = b p then 0 else Real.log p.val) / Real.log R := by
    refine
      (pi_norm_le_iff_of_nonneg (div_nonneg (Finset.sum_nonneg fun p _ ↦ hs p) hlog.le)).mpr fun i ↦
        ?_
    change
      |Real.log (primeAssignmentTuple b i) / Real.log R -
            Real.log (primeAssignmentTuple a i) / Real.log R| ≤
        _
    rw [← sub_div, abs_div, abs_of_pos hlog]
    exact
      div_le_div_of_nonneg_right
        ((norm_le_pi_norm
              ((fun i ↦ Real.log (primeAssignmentTuple b i)) -
                (fun i ↦ Real.log (primeAssignmentTuple a i)))
              i).trans
          (prime_assignment_log_dist hP a b))
        hlog.le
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
    ∃ C : NNReal,
      ∀ ⦃P : Finset ℕ⦄ (_hP : ∀ p ∈ P, p.Prime) {R : ℕ},
        1 < R →
          (∏ p ∈ P, p) ≤ R →
          ∀ (J : ↥P → Finset ι) (a : ↥P → ι),
            (∀ p, a p ∈ J p) →
              |∑ b ∈ Fintype.piFinset J,
                    (maynardLogSample R (primeAssignmentTuple b) -
                        maynardLogSample R (primeAssignmentTuple a)) *
                      ∏ p : ↥P, sieveAssignmentFactor p.val (a p) (b p)| ≤
                ∑ p : ↥P,
                  ((C : ℝ) / Real.log R * Real.log p.val) *
                    (((J p).card - 1 : ℝ) *
                      ∏ q ∈ Finset.univ.erase p, ((q.val : ℝ) + (J q).card - 2)) := by
  classical
  obtain ⟨C, hC⟩ := maynard_sample_assignment_cost (ι := ι)
  refine ⟨C, fun P hP R hR hPR J a ha ↦ ?_⟩
  exact
    sieve_assignment_profile_error J Subtype.val a ha (fun p ↦ (hP p.val p.property).pos)
      (fun b ↦ maynardLogSample R (primeAssignmentTuple b))
      (fun p ↦ (C : ℝ) / Real.log R * Real.log p.val) (fun b _ ↦ hC hP hR hPR a b)

/-- The error from freezing the sampled profile in an actual fixed-product
row of the affine moment. The marked cost is `C log p / log R`, and the
multiplicities are the actual counts of root residues. -/
public theorem maynard_sample_fibre_error {ι : Type*} [Fintype ι] :
    ∃ C : NNReal,
      ∀ ⦃A B r : ι → ℕ⦄ ⦃W R : ℕ⦄,
        (∀ i, (A i).Coprime (B i)) →
          1 < R →
            r ∈ maynardAffineInput A B W R →
              let n := ∏ i, r i
              let ω := affineSieveRootCount Finset.univ A B
              |∑ s ∈ maynardAffineInput A B W R with (∏ i, s i) = n,
                    (maynardLogSample R s - maynardLogSample R r) *
                      ∏ p ∈ n.primeFactors, maynardPrimeRow r s p| ≤
                ∑ p ∈ n.primeFactors,
                  ((C : ℝ) / Real.log R * Real.log p) *
                    (((ω p : ℝ) - 1) * ∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2)) := by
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
    have hpa : p.val ∈ (r (a p)).primeFactors :=
      har ▸ (prime_assignment_mem_factors a hP).mpr ⟨p.property, rfl⟩
    have hpb := (prime_assignment_mem_factors b hP (i := b p)).mpr ⟨p.property, rfl⟩
    rw [maynardPrimeRow, tuple_prime_coordinate_eq hn hpa, tuple_prime_coordinate_eq hb hpb]
  have hsum := hC hP hR ((Nat.prod_primeFactors_of_squarefree hn).trans_le hnR) J a ha
  have hj (p : ↥n.primeFactors) : (J p).card = ω p.val :=
    sieve_prime_choices_card Finset.univ A B (hP p.val p.property) (fun i _ ↦ hAB i)
  have hindex (p : ↥n.primeFactors) :
    (∏ q ∈ Finset.univ.erase p, ((q.val : ℝ) + ω q.val - 2)) =
      ∏ q ∈ n.primeFactors.erase p.val, ((q : ℝ) + ω q - 2) := by
    refine
      Finset.prod_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.property⟩
    · obtain ⟨hq', hq⟩ := Finset.mem_erase.mp hq
      exact
        ⟨⟨q, hq⟩, Finset.mem_erase.mpr ⟨fun h ↦ hq' (congrArg Subtype.val h), Finset.mem_univ _⟩,
          rfl⟩
  simp only [har, hj, hindex] at hsum
  simp only [hk]
  rw [←
    Finset.sum_coe_sort n.primeFactors
      (fun p : ℕ ↦
        ((C : ℝ) / Real.log R * Real.log p) *
          (((ω p : ℝ) - 1) * ∏ q ∈ n.primeFactors.erase p, ((q : ℝ) + ω q - 2)))]
  exact hsum

/-- Distinct products have zero row kernel. Their squarefree prime
supports differ, so the sum has a vanishing one-prime factor. -/
private theorem maynard_prime_row_product_zero {ι : Type*} [Fintype ι] {r s : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) (hs : Squarefree (∏ i, s i)) (h : (∏ i, r i) ≠ ∏ i, s i) :
    ∏ p ∈ (∏ i, r i).primeFactors ∪ (∏ i, s i).primeFactors, maynardPrimeRow r s p = 0 := by
  classical
  simp only [← maynard_prime_row_eq r s, ← sum_selected_prime_pairs_finset hr hs]
  exact
    sum_selected_prime_pairs_zero hr hs
      (fun h' ↦
        h
          ((Nat.prod_primeFactors_of_squarefree hr).symm.trans
            (h' ▸ Nat.prod_primeFactors_of_squarefree hs)))

/-- Group the main term for any seed profile by equal input products.
Unequal products cancel and the two denominators in each row agree. -/
public theorem maynard_param_main_rows_of_profile {ι : Type*} [Fintype ι] (A B : ι → ℕ)
    (W v R Y : ℕ) (y : (ι → ℕ) → ℝ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff :=
      maynardTupleCoeff (maynardAffineInput A B W R) (affineSieveRootCount Finset.univ A B) y
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        ((Y : ℝ) / W) * (y r / (sieveLocalDenom ω (∏ i, r i) : ℝ) ^ 2) *
          ∑ s ∈ S with (∏ i, s i) = (∏ i, r i),
            y s * ∏ p ∈ (∏ i, r i).primeFactors, maynardPrimeRow r s p := by
  classical
  intro S D coeff ω
  rw [maynard_param_main_euler_prod_of_profile A B W v R Y y]
  simp only [maynard_prime_row_eq]
  have hs (r : ι → ℕ) (hr : r ∈ S) : Squarefree (∏ i, r i) := (Finset.mem_filter.mp hr).2.1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs' ↦ ?_
  by_cases h : (∏ i, s i) = ∏ i, r i
  · rw [ite_eq_left h, h, Finset.union_self]
    change
      y r / (sieveLocalDenom ω (∏ i, r i) : ℝ) *
          (y s / (sieveLocalDenom ω (∏ i, r i) : ℝ) *
            ((Y : ℝ) / W * ∏ p ∈ (∏ i, r i).primeFactors, maynardPrimeRow r s p)) =
        _
    simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  · rw [ite_eq_right h, maynard_prime_row_product_zero (hs r hr) (hs s hs') (Ne.symm h)]
    simp only [mul_zero]

/-- Group the concrete Maynard profile's main term by input product. -/
public theorem maynard_param_main_rows {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let coeff := maynardAffineCoeff A B W R
    let y := maynardLogSample R
    let ω := affineSieveRootCount Finset.univ A B
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))) =
      ∑ r ∈ S,
        ((Y : ℝ) / W) * (y r / (sieveLocalDenom ω (∏ i, r i) : ℝ) ^ 2) *
          ∑ s ∈ S with (∏ i, s i) = (∏ i, r i),
            y s * ∏ p ∈ (∏ i, r i).primeFactors, maynardPrimeRow r s p := by
  simpa only [maynardAffineCoeff, maynardLogSample] using
    maynard_param_main_rows_of_profile A B W v R Y
      (fun r ↦ maynardProfile (fun i ↦ Real.log (r i) / Real.log R))

/-- A uniform profile bound controls the absolute all-parameter main
term by its square times the total normalized absolute row mass.
The profile may depend on a fixed residue, as in a small-factor moment. -/
public theorem maynard_param_main_abs_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ)
    (y : (ι → ℕ) → ℝ) (hAB : ∀ i, (A i).Coprime (B i)) {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ r ∈ maynardAffineInput A B W R, |y r| ≤ M) :
    let S := maynardAffineInput A B W R
    let D := maynardDivisorTuples S R
    let ω := affineSieveRootCount Finset.univ A B
    let coeff := maynardTupleCoeff S ω y
    |∑ d ∈ D,
          ∑ e ∈ D,
            coeff d * coeff e *
              ((tuplePairRoot Finset.univ A B d e W v).elim 0
                (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))| ≤
      ((Y : ℝ) / W) * M ^ 2 *
        ∑ r ∈ S,
          (∏ p ∈ (∏ i, r i : ℕ).primeFactors, ((p : ℝ) + ω p - 2)) /
            (sieveLocalDenom ω (∏ i, r i) : ℝ) ^ 2 := by
  classical
  intro S D ω coeff
  rw [maynard_param_main_rows_of_profile A B W v R Y y]
  have hY : 0 ≤ (Y : ℝ) / W := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  let n := ∏ i, r i
  let T := S.filter fun s ↦ (∏ i, s i) = n
  let g (s : ι → ℕ) := ∏ p ∈ n.primeFactors, maynardPrimeRow r s p
  let den := (sieveLocalDenom ω n : ℝ) ^ 2
  have hden : 0 ≤ den := sq_nonneg _
  have hrow : |∑ s ∈ T, y s * g s| ≤ M * ∏ p ∈ n.primeFactors, ((p : ℝ) + ω p - 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ s ∈ T, M * |g s| :=
        Finset.sum_le_sum fun s hs ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hy s (Finset.mem_filter.mp hs).1) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, maynard_input_abs_row_sum hAB hr]
  change |((Y : ℝ) / W) * (y r / den) * (∑ s ∈ T, y s * g s)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hY, abs_div, abs_of_nonneg hden]
  calc
    _ ≤ ((Y : ℝ) / W) * (M / den) * (M * ∏ p ∈ n.primeFactors, ((p : ℝ) + ω p - 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hy r hr) hden) hY) hrow
        (abs_nonneg _) (mul_nonneg hY (div_nonneg hM hden))
    _ = _ := by
      simp only [div_eq_mul_inv, pow_two]; ring

/-- Multiplying one positive coordinate by a prime at most the cutoff
changes the logarithmic profile by at most a fixed constant times
`log p / log R`. Use the doubled cube so insertion may cross the cutoff. -/
public theorem maynard_sample_insert_cost {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ {R p : ℕ},
        1 < R →
          1 ≤ p →
          p ≤ R →
          ∀ (r : ι → ℕ),
            (∀ i, 1 ≤ r i ∧ r i ≤ R) →
              ∀ j : ι,
                |maynardLogSample R (fun i ↦ if i = j then p * r i else r i) -
                      maynardLogSample R r| ≤
                  (C : ℝ) * (Real.log p / Real.log R) := by
  classical
  obtain ⟨C, hC⟩ :=
    (maynard_profile_contDiffOn (ι := ι) 2).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _)
      isCompact_Icc
  refine ⟨C, fun {R p} hR hp hpR r hr j ↦ ?_⟩
  let t (i : ι) := Real.log (r i) / Real.log R
  let v (i : ι) := Real.log (if i = j then p * r i else r i : ℕ) / Real.log R
  let l := Real.log (p : ℝ) / Real.log R
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hcoord (n : ℕ) (h : 1 ≤ n) (h' : n ≤ R) :
    0 ≤ Real.log (n : ℝ) / Real.log R ∧ Real.log (n : ℝ) / Real.log R ≤ 1 :=
    ⟨div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr h)) hlog.le,
      (div_le_one hlog).mpr (Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr h'))⟩
  have hl := hcoord p hp hpR
  have ht (i : ι) := hcoord (r i) (hr i).1 (hr i).2
  have hv (i : ι) : v i = t i + if i = j then l else 0 := by
    by_cases h : i = j
    · simp only [v, t, l, h, ite_true, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hr j).1)),
        add_div, add_comm]
    · simp only [v, t, h, ite_false, add_zero]
  have hBox : t ∈ (Set.Icc 0 2 : Set (ι → ℝ)) :=
    ⟨fun i ↦ (ht i).1, fun i ↦ by
      change t i ≤ (2 : ℝ)
      exact (ht i).2.trans (by norm_num only)⟩
  have hBox' : v ∈ (Set.Icc 0 2 : Set (ι → ℝ)) := by
    constructor
    · intro i
      rw [show (0 : ι → ℝ) i = 0 from rfl, hv i]
      exact add_nonneg (ht i).1 (ite_nonneg hl.1 le_rfl)
    · intro i
      change v i ≤ (2 : ℝ)
      rw [hv i]
      have hle : (if i = j then l else 0) ≤ 1 := by
        split
        · exact hl.2
        · exact zero_le_one
      simpa only [one_add_one_eq_two] using add_le_add (ht i).2 hle
  have hn : ‖v - t‖ ≤ l := by
    refine (pi_norm_le_iff_of_nonneg hl.1).mpr fun i ↦ ?_
    change |v i - t i| ≤ l
    rw [hv i, add_sub_cancel_left]
    split
    · exact abs_of_nonneg hl.1 |>.le
    · rw [abs_zero]
      exact hl.1
  exact
    (lipschitzOnWith_iff_norm_sub_le.mp hC hBox' hBox).trans
      (mul_le_mul_of_nonneg_left hn C.coe_nonneg)

/-- The profile obtained after fixing one root of a marked prime.
It combines the sample with the prime absent and the samples with the
prime inserted at an eligible coordinate. The fixed root determines
which insertion contributes the factor `1 - p`. -/
@[expose]
public noncomputable def maynardRootSample {ι : Type*} [Fintype ι] [DecidableEq ι] (R p : ℕ)
    (U : Finset ι) (i : ι) (r : ι → ℕ) : ℝ :=
  maynardLogSample R r +
    ∑ j ∈ U,
      ((if j = i then 1 - (p : ℝ) else 1) / ((p : ℝ) - U.card)) *
        maynardLogSample R (fun k ↦ if k = j then p * r k else r k)

/-- The profile after restricting to a root combines the omitted-prime
sample with the samples obtained by inserting the prime. The constant
part cancels, giving a uniform logarithmic saving for the new profile. -/
public theorem maynard_marked_sample_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ {R p : ℕ},
        1 < R →
          1 ≤ p →
          p ≤ R →
          ∀ (r : ι → ℕ),
            (∀ j, 1 ≤ r j ∧ r j ≤ R) →
              ∀ (U : Finset ι) {i : ι},
                i ∈ U →
                  2 * U.card < p →
                  |maynardRootSample R p U i r| ≤ 3 * (C : ℝ) * (Real.log p / Real.log R) := by
  obtain ⟨C, hC⟩ := maynard_sample_insert_cost (ι := ι)
  refine ⟨C, fun {R p} hR hp hpR r hr U {i} hi hsize ↦ ?_⟩
  have hl : 0 ≤ Real.log (p : ℝ) / Real.log R :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp))
      (Real.log_nonneg (Nat.one_le_cast.mpr hR.le))
  have hsize' : 2 * (U.card : ℝ) < p := by exact_mod_cast hsize
  rw [maynardRootSample, mul_assoc]
  exact
    maynard_factor_root_error U hi hsize' _ _ (mul_nonneg C.coe_nonneg hl)
      (fun j _ ↦ hC hR hp hpR r hr j)

/-- The affine seed family lies in the positive coordinate box, so
the bounded profile estimate for a prime insertion applies to every seed. -/
private theorem maynard_seed_coord_bounds {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) (j : ι) : 1 ≤ r j ∧ r j ≤ R := by
  classical exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 j)

/-- For the profile with a fixed root, the absolute quadratic main
term gains two powers of the prime-insertion saving. The remaining
factor is the normalized absolute row mass on the affine input. -/
public theorem maynard_root_main_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (W v R Y p : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            1 < R →
              1 ≤ p →
                p ≤ R →
                  ∀ (U : Finset ι) {i : ι},
                    i ∈ U →
                      2 * U.card < p →
                        let S := maynardAffineInput A B W R
                        let D := maynardDivisorTuples S R
                        let ω := affineSieveRootCount Finset.univ A B
                        let coeff := maynardTupleCoeff S ω (maynardRootSample R p U i)
                        |∑ d ∈ D,
                              ∑ e ∈ D,
                                coeff d * coeff e *
                                  ((tuplePairRoot Finset.univ A B d e W v).elim 0
                                    (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ W d e))| ≤
                          ((Y : ℝ) / W) * (C * (Real.log p / Real.log R)) ^ 2 *
                            ∑ r ∈ S,
                              (∏ q ∈ (∏ j, r j : ℕ).primeFactors, ((q : ℝ) + ω q - 2)) /
                                (sieveLocalDenom ω (∏ j, r j) : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := maynard_marked_sample_le (ι := ι)
  refine ⟨3 * (C : ℝ), mul_nonneg (by norm_num only) C.coe_nonneg, ?_⟩
  intro A B W v R Y p hAB hR hp hpR U i hi hsize
  have hl :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp))
      (Real.log_nonneg (Nat.one_le_cast.mpr hR.le))
  refine
    maynard_param_main_abs_le A B W v R Y _ hAB
      (mul_nonneg (mul_nonneg (by norm_num only) C.coe_nonneg) hl) fun r hr ↦ ?_
  exact hC hR hp hpR r (maynard_seed_coord_bounds hr) U hi hsize

private theorem marked_divisor_tests {ι : Type*} [Fintype ι] {A B d r : ι → ℕ} {W R p : ℕ}
    (hp : p.Prime) (hd : d ∈ maynardAffineInput A B (W * p) R) (j : ι) :
    (by classical exact (∀ k, d k ∣ (if k = j then p * r k else r k))) ↔ (∀ k, d k ∣ r k) := by
  classical
  constructor
  · intro h k
    by_cases hk : k = j
    · have hc := hp.coprime_iff_not_dvd.mpr (maynard_refined_input_no_prime hp hd k)
      exact hc.symm.dvd_mul_left.mp (by simpa only [hk, ite_true] using h k)
    · simpa only [ite_eq_right hk] using h k
  · intro h k
    by_cases hk : k = j
    · simpa only [ite_eq_left hk] using (h k).trans (dvd_mul_left (r k) p)
    · simpa only [ite_eq_right hk] using h k

private theorem two_marked_divisor_tests {ι : Type*} [Fintype ι] {A B d r : ι → ℕ} {W R p : ℕ}
    (hp : p.Prime) (hr : r ∈ maynardAffineInput A B (W * p) R) (i j : ι) :
    (by
        classical
          exact (∀ k, (if k = i then p * d k else d k) ∣ (if k = j then p * r k else r k))) ↔
      i = j ∧ (∀ k, d k ∣ r k) := by
  classical
  constructor
  · intro h
    have he : i = j := by
      by_contra hne
      have h' : p * d i ∣ r i := by
        simpa only [ite_true, ite_eq_right hne, ite_eq_left rfl] using h i
      exact (maynard_refined_input_no_prime hp hr i) ((dvd_mul_right p (d i)).trans h')
    subst j
    refine ⟨rfl, fun k ↦ ?_⟩
    by_cases hk : k = i
    · apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      simpa only [ite_eq_left hk] using h k
    · simpa only [ite_eq_right hk] using h k
  · rintro ⟨rfl, h⟩ k
    by_cases hk : k = i
    · simpa only [ite_eq_left hk] using Nat.mul_dvd_mul_left p (h k)
    · simpa only [ite_eq_right hk] using h k

/-- The two compatible divisor coefficients combine to the coefficient
of the fixed-root profile on the refined modulus. The inserted divisor
contributes its Möbius factor `-p` only at the fixed root. -/
public theorem maynard_root_coeff_eq {ι : Type*} [Fintype ι] {A B d : ι → ℕ} {W R p : ℕ} {i : ι}
    (hp : p.Prime) (hWp : W.Coprime p) (hlarge : 2 * Fintype.card ι < p)
    (hAB : ∀ k, (A k).Coprime (B k)) (hR : 1 < R) (hd : d ∈ maynardAffineInput A B (W * p) R) :
    (by
      classical
        exact
        maynardAffineCoeff A B W R d +
            maynardAffineCoeff A B W R (fun k ↦ if k = i then p * d k else d k) =
          maynardTupleCoeff (maynardAffineInput A B (W * p) R)
            (affineSieveRootCount Finset.univ A B)
            (maynardRootSample R p (sievePrimeChoices Finset.univ A B p) i) d) := by
  classical
  let S := maynardAffineInput A B W R
  let E := maynardAffineInput A B (W * p) R
  let U := sievePrimeChoices Finset.univ A B p
  let ω := affineSieveRootCount Finset.univ A B
  let L (r : ι → ℕ) := (sieveLocalDenom ω (∏ k, r k) : ℝ)
  let y := maynardLogSample (ι := ι) R
  let ins (j : ι) (r : ι → ℕ) (k : ι) := if k = j then p * r k else r k
  let m (r : ι → ℕ) := ((ArithmeticFunction.moebius (∏ k, r k) : ℤ) : ℝ) * (∏ k, r k : ℕ)
  let F (a r : ι → ℕ) : ℝ := if ∀ k, a k ∣ r k then y r / L r else 0
  let G (r : ι → ℕ) := F d r - (p : ℝ) * F (ins i d) r
  have hcop (r : ι → ℕ) (hr : r ∈ E) : p.Coprime (∏ k, r k) :=
    Nat.coprime_prod_right_iff.mpr fun k _ ↦
      hp.coprime_iff_not_dvd.mpr (maynard_refined_input_no_prime hp hr k)
  have hm : m (ins i d) = -(p : ℝ) * m d := by
    change ((ArithmeticFunction.moebius (∏ k, ins i d k) : ℤ) : ℝ) * ((∏ k, ins i d k : ℕ) : ℝ) = _
    rw [sieve_insert_prod p d i,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop d hd),
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Nat.cast_mul]
    simp only [m]
    ring
  have hω : ω p ≤ p := by
    have h := affine_sieve_root_count_le Finset.univ A B hp (fun k _ ↦ hAB k)
    rw [Finset.card_univ] at h
    exact h.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hlarge.le)
  have hU : U.card = ω p := sieve_prime_choices_card Finset.univ A B hp (fun k _ ↦ hAB k)
  have hL (r : ι → ℕ) (hr : r ∈ E) (j : ι) : L (ins j r) = ((p : ℝ) - U.card) * L r := by
    change (sieveLocalDenom ω (∏ k, ins j r k) : ℝ) = _
    rw [sieve_insert_prod p r j, sieve_local_denom_mul ω (hcop r hr), Nat.cast_mul, hU]
    have hsingle : sieveLocalDenom ω p = p - ω p := by
      rw [sieveLocalDenom, hp.primeFactors, Finset.prod_singleton]
    rw [hsingle, Nat.cast_sub hω]
  have hG (r : ι → ℕ) (hr : r ∈ E) : G r = if ∀ k, d k ∣ r k then y r / L r else 0 := by
    have hh : ¬∀ k, ins i d k ∣ r k := fun h ↦
      maynard_refined_input_no_prime hp hr i
        ((dvd_mul_right p (d i)).trans (by simpa only [ins, ite_eq_left rfl] using h i))
    simp only [G, F, ite_eq_right hh, mul_zero, sub_zero]
  have hGi (r : ι → ℕ) (hr : r ∈ E) (j : ι) :
    G (ins j r) =
      if ∀ k, d k ∣ r k then
        ((if j = i then 1 - (p : ℝ) else 1) / ((p : ℝ) - U.card)) * y (ins j r) / L r
      else 0 := by
    have h₁ : (∀ k, d k ∣ ins j r k) ↔ ∀ k, d k ∣ r k := marked_divisor_tests hp hd j
    have h₂ : (∀ k, ins i d k ∣ ins j r k) ↔ i = j ∧ (∀ k, d k ∣ r k) :=
      two_marked_divisor_tests hp hr i j
    simp only [G, F, h₁, h₂, hL r hr j]
    by_cases h : ∀ k, d k ∣ r k
    · by_cases hij : i = j
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨hij, h⟩, ite_eq_left hij.symm]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (fun hh ↦ hij hh.1),
          ite_eq_right (Ne.symm hij), mul_zero, sub_zero]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (fun hh ↦ h hh.2), mul_zero, sub_zero]
  have hcoeff (a : ι → ℕ) : maynardAffineCoeff A B W R a = m a * ∑ r ∈ S, F a r := by
    rw [maynardAffineCoeff, maynardTupleCoeff, Finset.sum_filter]
    rfl
  have hsplit (r : ι → ℕ) (hr : r ∈ E) :
    (if p * (∏ k, r k) ≤ R then ∑ j ∈ U, G (ins j r) else 0) = ∑ j ∈ U, G (ins j r) := by
    by_cases h : p * (∏ k, r k) ≤ R
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hpos (k : ι) : 0 < ins j r k := by
        have hh := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 k)).1
        by_cases hk : k = j
        · simpa only [ins, ite_eq_left hk] using Nat.mul_pos hp.pos hh
        · simpa only [ins, ite_eq_right hk] using (show 0 < r k from hh)
      have hcut : R ≤ ∏ k, ins j r k := by
        rw [sieve_insert_prod p r j]
        exact (lt_of_not_ge h).le
      have hz : y (ins j r) = 0 := maynard_profile_eq_zero_of_prod hR hpos hcut
      simp only [hGi r hr j, hz, mul_zero, zero_div, ite_self]
  change
    maynardAffineCoeff A B W R d + maynardAffineCoeff A B W R (ins i d) =
      maynardTupleCoeff E ω (maynardRootSample R p U i) d
  rw [hcoeff, hcoeff, hm, maynardTupleCoeff, Finset.sum_filter]
  have halg :
    m d * (∑ r ∈ S, F d r) + (-(p : ℝ) * m d) * (∑ r ∈ S, F (ins i d) r) = m d * ∑ r ∈ S, G r := by
    simp only [G, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [halg, maynard_seed_erase_sum A B W R hp hWp hlarge hAB G]
  apply congrArg (m d * ·)
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  change G r + (if p * (∏ k, r k) ≤ R then ∑ j ∈ U, G (ins j r) else 0) = _
  rw [hsplit r hr, hG r hr]
  by_cases h : ∀ k, d k ∣ r k
  · simp only [ite_eq_left h, hGi r hr, maynardRootSample, add_div, Finset.sum_div, y, ins, L]
  · simp only [ite_eq_right h, hGi r hr, Finset.sum_const_zero, add_zero]

/-- The small-factor main term at a compatible residue is exactly the
quadratic main term of the fixed-root profile. This identifies the
qualitative reindexing with the profile that exhibits local cancellation. -/
public theorem maynard_factor_main_eq_root {ι : Type*} [Fintype ι] (A B : ι → ℕ) (W v R Y : ℕ)
    (j : ι) {p r : ℕ} {i : ι} (hp : p.Prime) (hWp : W.Coprime p) (hlarge : 2 * Fintype.card ι < p)
    (hAB : ∀ k, (A k).Coprime (B k)) (hR : 1 < R) (hr : affineFactorRoot (A j) (B j) W v p = some r)
    (hroot : sieveRootIndex Finset.univ (fun k u ↦ A k * u + B k) p r = some i)
    (hi : p ∣ A i * r + B i) :
    let S := maynardAffineInput A B W R
    let E := maynardAffineInput A B (W * p) R
    let D := maynardDivisorTuples E R
    let c : (ι → ℕ) → ℝ := by
      classical
        exact
        maynardTupleCoeff E (affineSieveRootCount Finset.univ A B)
          (maynardRootSample R p (sievePrimeChoices Finset.univ A B p) i)
    dyadicTupleFactorMain (maynardDivisorTuples S R) A B (maynardAffineCoeff A B W R) W v Y j p =
      ∑ d ∈ D,
        ∑ e ∈ D,
          c d * c e *
            ((tuplePairRoot Finset.univ A B d e (W * p) r).elim 0
              (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ (W * p) d e)) := by
  classical
  intro S E D c
  rw [maynard_factor_main_two_lifts A B W v R Y j hp hWp hr hroot hi,
    show D = E from maynard_affine_divisors_eq A B (W * p) R]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
  exact
    congrArg
      (fun x : ℝ ↦
        x *
          ((tuplePairRoot Finset.univ A B d e (W * p) r).elim 0
            (fun _ ↦ (Y : ℝ) / tuplePairModulus Finset.univ (W * p) d e)))
      (congrArg₂ (· * ·) (maynard_root_coeff_eq hp hWp hlarge hAB hR hd (i := i))
        (maynard_root_coeff_eq hp hWp hlarge hAB hR he (i := i)))

end PseudoPrime.AnalyticNumberTheory.AGP
