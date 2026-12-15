/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitProfile
public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveEuler

/-! # Freezing the sampled profile in the Maynard prime-hit transform -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Freeze a retained assignment by leaving its coordinates in place
and assigning every other prime of the seed to the hit coordinate. -/
@[expose]
public noncomputable def maynardHitFreeze {ι : Type*} (m : ι) {V Q : Finset ℕ} (a : ↥V → Option ι)
    (p : ↥Q) : ι :=
  if hp : p.val ∈ V then (a ⟨p.val, hp⟩).getD m else m

/-- The error from freezing the sampled profile on a fixed seed-product
fibre is bounded by the absolute logarithmic cost of moving its primes.
Each marked-prime term factors independently at the other primes. -/
public theorem maynard_hit_fibre_freeze_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ (A B : ι → ℕ) (m : ι),
        (∀ i, (A i).Coprime (B i)) →
          ∀ {W R n : ℕ},
            Squarefree n →
              n ≤ R →
                W.Coprime n →
                  1 < R →
                    (∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) →
                      ∀ {P V : Finset ℕ},
                        n.primeFactors ⊆ P →
                          V ⊆ n.primeFactors →
                            ∀ {a : ↥V → Option ι},
                              a ∈ maynardHitAssignments A B m V →
                                let Q := n.primeFactors
                                let J (p : ↥Q) := sievePrimeChoices Finset.univ A B p.val
                                let f (p : ↥Q) (i : ι) := maynardHitSeedFactor A B m a p.val i
                                let b₀ (p : ↥Q) := maynardHitFreeze m a p
                                let w (p : ↥Q) (i : ι) :=
                                  if b₀ p = i then (0 : ℝ) else Real.log p.val
                                let S :=
                                  (maynardAffineInput A B W R).filter fun r ↦
                                    (∏ i, r i) = n ∧ maynardHitRestriction A B m V r = a
                                let g (r : ι → ℕ) := maynardHitSeedWeight A B m P V r
                                |(∑ r ∈ S, g r * maynardLogSample R r) -
                                      (∑ r ∈ S, g r) *
                                        maynardLogSample R (primeAssignmentTuple b₀)| ≤
                                  (C : ℝ) / Real.log R *
                                    ∑ p : ↥Q,
                                      (∑ i ∈ J p, |f p i| * w p i) *
                                        ∏ q ∈ Finset.univ.erase p, ∑ j ∈ J q, |f q j| := by
  obtain ⟨C, hC⟩ := maynard_sample_assignment_cost (ι := ι)
  refine ⟨C, ?_⟩
  intro A B m hAB W R n hn hnR hW hR hlarge P V hP hV a ha Q J f b₀ w S g
  let F (r : ι → ℕ) := maynardLogSample R r - maynardLogSample R (primeAssignmentTuple b₀)
  let D := Fintype.piFinset J
  let L := (C : ℝ) / Real.log R
  have hpr : ∀ p ∈ Q, p.Prime := fun _ h ↦ Nat.prime_of_mem_primeFactors h
  have hprod : (∏ p ∈ Q, p) ≤ R := (Nat.prod_primeFactors_of_squarefree hn).trans_le hnR
  have hb (b : ↥Q → ι) : |F (primeAssignmentTuple b)| ≤ L * ∑ p, w p (b p) := by
    have h := hC hpr hR hprod b₀ b
    change |F (primeAssignmentTuple b)| ≤ _
    refine h.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [w]
    split
    · rw [mul_zero]
    · rfl
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  change |∑ r ∈ S, g r * F r| ≤ _
  rw [maynard_hit_seed_fibre_weighted A B m hAB hn hnR hW hlarge hP hV ha F]
  change |∑ b ∈ D, (∏ p, f p (b p)) * F (primeAssignmentTuple b)| ≤ _
  calc
    _ ≤ ∑ b ∈ D, (∏ p, |f p (b p)|) * |F (primeAssignmentTuple b)| := by
      simpa only [abs_mul, Finset.abs_prod] using
        Finset.abs_sum_le_sum_abs (fun b ↦ (∏ p, f p (b p)) * F (primeAssignmentTuple b)) D
    _ ≤ ∑ b ∈ D, (∏ p, |f p (b p)|) * (L * ∑ p, w p (b p)) :=
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hb b) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = ∑ b ∈ D, L * ∑ p, (∏ q, |f q (b q)|) * w p (b p) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_left_comm _ L, Finset.mul_sum (a := (∏ q, |f q (b q)|))]
    _ = L * ∑ p : ↥Q, ∑ b ∈ D, (∏ q, |f q (b q)|) * w p (b p) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      refine congrArg (L * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
      exact euler_weighted_factor J (fun p i ↦ |f p i|) w p

/-- An omitted prime at an allowed coordinate has absolute weight
at most twice the reciprocal of the prime. -/
private theorem hit_omitted_at_allowed_le {ι : Type*} (A B : ι → ℕ) (m : ι) {p : ℕ} (hp : p.Prime)
    {i : ι} (hi : primeHitAllowed A B m p i) :
    |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))| ≤ 2 / (p : ℝ) := by
  rw [primeHitCoordinate, ite_eq_left hi, maynardHitOmitted, affinePrimeFactor]
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  by_cases h : p ∣ A m
  · rw [ite_eq_left h, div_self hp'.ne', sub_self, abs_zero]
    exact div_nonneg zero_le_two hp'.le
  · rw [ite_eq_right h, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hd : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
    have he : 1 - (p : ℝ) / (p - 1) = -(1 / ((p : ℝ) - 1)) := by
      rw [← neg_div]
      apply (eq_div_iff hd.ne').mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [he, abs_neg, abs_of_nonneg (one_div_nonneg.mpr hd.le)]
    apply (div_le_div_iff₀ hd hp').mpr
    have h2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le
    linarith only [h2]

/-- The absolute sum of the omitted weights has one possible
unit contribution and at most twice a reciprocal from each of the
remaining coordinates. -/
public theorem maynard_hit_omitted_abs_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ sievePrimeChoices Finset.univ A B p,
        |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))|) ≤
      1 + 2 * (Fintype.card ι : ℝ) / p := by
  classical
  let J := sievePrimeChoices Finset.univ A B p
  let G := maynardHitChoices A B m p
  let E := J.filter (fun i ↦ ¬primeHitAllowed A B m p i)
  have hcard : (E.card : ℝ) ≤ 1 := by
    have he := maynard_hit_removed_card A B m hAB hp
    change E.card = _ at he
    have h : E.card ≤ 1 := by
      rw [he]
      split
      · exact Nat.zero_le _
      · rfl
    exact_mod_cast h
  have hG : (G.card : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr (Finset.card_le_univ G)
  let f (i : ι) := |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))|
  change (∑ i ∈ J, f i) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not J (primeHitAllowed A B m p)]
  have hE (i : ι) (hi : i ∈ E) : f i = 1 := by
    dsimp only [f]
    rw [primeHitCoordinate, ite_eq_right (Finset.mem_filter.mp hi).2, maynardHitOmitted, abs_one]
  change (∑ i ∈ G, f i) + ∑ i ∈ E, f i ≤ _
  rw [Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (∑ _i ∈ G, 2 / (p : ℝ)) + 1 :=
      add_le_add
        (Finset.sum_le_sum fun _ hi ↦
          hit_omitted_at_allowed_le A B m hp (Finset.mem_filter.mp hi).2)
        hcard
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm (G.card : ℝ) 2, add_comm]
      exact
        add_le_add_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG zero_le_two)
            (Nat.cast_nonneg _))
          1

/-- At a prime with distinct primitive roots the hit coordinate is
the only possible unit contribution. Moving the prime to another
coordinate therefore costs only the reciprocal terms. -/
public theorem maynard_hit_omitted_moved_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime)
    (hbad : ¬p ∣ affineRootBadProduct Finset.univ A B) :
    (∑ i ∈ sievePrimeChoices Finset.univ A B p with i ≠ m,
        |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))|) ≤
      2 * (Fintype.card ι : ℝ) / p := by
  classical
  let J := sievePrimeChoices Finset.univ A B p
  let D := J.filter fun i ↦ i ≠ m
  let E := J.filter fun i ↦ ¬primeHitAllowed A B m p i
  have ha : ¬p ∣ A m := fun h ↦
    hbad ((h.trans (Finset.dvd_prod_of_mem A (Finset.mem_univ m))).trans (dvd_mul_right _ _))
  have hJ : J = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    rw [sieve_prime_choices_card Finset.univ A B hp (fun i _ ↦ hAB i),
      affine_root_count_of_not_dvd Finset.univ A B hp (fun i _ ↦ hAB i) hbad, Finset.card_univ]
  have hm : m ∈ E := Finset.mem_filter.mpr ⟨hJ.symm ▸ Finset.mem_univ m, fun h ↦ h Nat.ModEq.rfl⟩
  have hc : E.card = 1 := (maynard_hit_removed_card A B m hAB hp).trans (ite_eq_right ha)
  have he : E = {m} := by
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
    exact hj.trans (congrArg (fun i ↦ ({i} : Finset ι)) (Finset.mem_singleton.mp (hj ▸ hm)).symm)
  have hd (i : ι) (hi : i ∈ D) : primeHitAllowed A B m p i := by
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
    by_contra hh
    exact hn (Finset.mem_singleton.mp (he ▸ Finset.mem_filter.mpr ⟨hi, hh⟩))
  have hcard : (D.card : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr (Finset.card_le_univ D)
  change (∑ i ∈ D, |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))|) ≤ _
  calc
    _ ≤ ∑ _i ∈ D, 2 / (p : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ hit_omitted_at_allowed_le A B m hp (hd i hi)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm (D.card : ℝ) 2]
      exact
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard zero_le_two) (Nat.cast_nonneg _)

/-- A prescribed retained prime has exactly one possible assignment,
so it never contributes to the cost of moving primes in the frozen
profile. Its total absolute weight is its positive ratio. -/
public theorem maynard_hit_retained_freeze_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) {V Q : Finset ℕ} {a : ↥V → Option ι}
    (ha : a ∈ maynardHitAssignments A B m V) (p : ↥Q) (hp : p.val ∈ V) :
    let J := sievePrimeChoices Finset.univ A B p.val
    let f := maynardHitSeedFactor A B m a p.val
    (∑ i ∈ J, |f i|) = (p.val : ℝ) / affinePrimeFactor (A m) p.val ∧
      (∑ i ∈ J, |f i| * (if maynardHitFreeze m a p = i then 0 else Real.log p.val)) = 0 := by
  intro J f
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha ⟨p.val, hp⟩)
  have hJ : i ∈ J := (Finset.mem_filter.mp hi).1
  have hall := (Finset.mem_filter.mp hi).2
  let u := (p.val : ℝ) / affinePrimeFactor (A m) p.val
  have hpos : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf (j : ι) : f j = if j = i then u else 0 := by
    dsimp only [f, maynardHitSeedFactor]
    rw [dite_eq_left hp, ← he]
    by_cases h : j = i
    · rw [h, ite_eq_left rfl, primeHitCoordinate, ite_eq_left hall, ite_eq_left rfl]
    · rw [ite_eq_right h, primeHitCoordinate]
      by_cases hj : primeHitAllowed A B m p.val j
      · rw [ite_eq_left hj, ite_eq_right (fun h' ↦ h (Option.some.inj h'))]
      · rw [ite_eq_right hj, ite_eq_right (fun h' ↦ Option.some_ne_none _ h'.symm)]
  constructor
  · have h (j : ι) : |f j| = if j = i then u else 0 := by
      by_cases hj : j = i
      · rw [hf, ite_eq_left hj, abs_of_nonneg hpos]
      · rw [hf, ite_eq_right hj, abs_zero]
    change (∑ j ∈ J, |f j|) = u
    simp only [h, Finset.sum_ite_eq', ite_eq_left hJ]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h : j = i
    · rw [h, maynardHitFreeze, dite_eq_left hp, ← he, Option.getD_some, ite_eq_left rfl, mul_zero]
    · rw [hf, ite_eq_right h, abs_zero, zero_mul]

/-- The normalized unretained mass is bounded by a harmonic weight
times a first-order correction. The normalized movement cost has
square-reciprocal size away from the exceptional product, and
reciprocal size at any prime above the sieve cutoff. -/
public theorem maynard_hit_omitted_normalized_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime)
    (hlarge : 2 * Fintype.card ι < p) :
    let J := sievePrimeChoices Finset.univ A B p
    let k : ℝ := Fintype.card ι
    let d := (p : ℝ) - affineSieveRootCount Finset.univ A B p
    let f (i : ι) := |maynardHitOmitted (A m) p (primeHitCoordinate A B m p (some i))| / d
    (∑ i ∈ J, f i) ≤ (1 + 8 * k / p) / p ∧
      (∑ i ∈ J with i ≠ m, f i) ≤ 5 / (p : ℝ) ∧
      (¬p ∣ affineRootBadProduct Finset.univ A B →
        (∑ i ∈ J with i ≠ m, f i) ≤ 4 * k / (p : ℝ) ^ 2) := by
  intro J k d f
  let ω : ℝ := affineSieveRootCount Finset.univ A B p
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hpk : 2 * k < p := by
    dsimp only [k]; exact_mod_cast hlarge
  have hw : ω ≤ k :=
    Nat.cast_le.mpr
      (by
        simpa only [Finset.card_univ] using
          affine_sieve_root_count_le Finset.univ A B hp (fun i _ ↦ hAB i))
  have hd : (p : ℝ) / 2 ≤ d := by
    change (p : ℝ) / 2 ≤ p - ω; linarith only [hw, hpk]
  have hd₀ : 0 < d := (half_pos hp₀).trans_le hd
  have hb : (1 + 2 * k / p) / d ≤ (1 + 8 * k / p) / (p : ℝ) := by
    apply (div_le_div_iff₀ hd₀ hp₀).mpr
    have h1 : (1 + 2 * k / (p : ℝ)) * p = p + 2 * k := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp₀.ne']
    rw [h1]
    have hcoef : 0 ≤ 1 + 8 * k / (p : ℝ) :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num only) hk) hp₀.le)
    have he : (1 + 8 * k / (p : ℝ)) * (p - k) = p + 7 * k - 8 * k * k / p := by
      rw [add_mul, mul_sub (8 * k / (p : ℝ)), div_mul_cancel₀ _ hp₀.ne', div_mul_eq_mul_div]
      ring
    have hmul : 8 * k * k / (p : ℝ) ≤ 4 * k := by
      apply (div_le_iff₀ hp₀).mpr
      have h := mul_le_mul_of_nonneg_left hpk.le (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hk)
      nlinarith only [h]
    calc
      _ ≤ (1 + 8 * k / (p : ℝ)) * (p - k) := by
        rw [he]; linarith only [hmul, hk]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) hcoef
  have hsum : (∑ i ∈ J, f i) ≤ (1 + 8 * k / p) / p := by
    dsimp only [f]
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right (maynard_hit_omitted_abs_le A B m hAB hp) hd₀.le).trans hb
  refine ⟨hsum, ?_, ?_⟩
  · have hcoef : 8 * k / (p : ℝ) ≤ 4 := by
      apply (div_le_iff₀ hp₀).mpr
      linarith only [hpk]
    calc
      _ ≤ ∑ i ∈ J, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ ↦ div_nonneg (abs_nonneg _) hd₀.le)
      _ ≤ _ := hsum.trans (div_le_div_of_nonneg_right (by linarith only [hcoef]) hp₀.le)
  · intro hbad
    dsimp only [f]
    rw [← Finset.sum_div]
    calc
      _ ≤ (2 * k / (p : ℝ)) / d :=
        div_le_div_of_nonneg_right (maynard_hit_omitted_moved_le A B m hAB hp hbad) hd₀.le
      _ ≤ (2 * k / (p : ℝ)) / ((p : ℝ) / 2) :=
        div_le_div_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two hk) hp₀.le) (half_pos hp₀) hd
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
        ring

/-- Dividing the complete fibre by its product denominator divides each
marked or unmarked local mass by the corresponding local denominator. -/
private theorem hit_marked_div_product {κ : Type*} [Fintype κ] [DecidableEq κ] (d x y : κ → ℝ) :
    (∑ p, y p * ∏ q ∈ Finset.univ.erase p, x q) / (∏ q, d q) =
      ∑ p, (y p / d p) * ∏ q ∈ Finset.univ.erase p, x q / d q := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ p), Finset.prod_div_distrib, div_mul_div_comm]

/-- After dividing the seed fibre by the original sieve denominator,
freeze its sampled profile at the hit coordinate. Only unretained
primes contribute to the logarithmic error. Its factor at a moved
prime is square-reciprocal away from the exceptional product. -/
public theorem maynard_hit_normalized_freeze_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ (A B : ι → ℕ) (m : ι),
        (∀ i, (A i).Coprime (B i)) →
          ∀ {W R n : ℕ},
            Squarefree n →
              n ≤ R →
                W.Coprime n →
                  1 < R →
                    (∀ p ∈ n.primeFactors, 2 * Fintype.card ι < p) →
                      ∀ {P V : Finset ℕ},
                        n.primeFactors ⊆ P →
                          V ⊆ n.primeFactors →
                            ∀ {a : ↥V → Option ι},
                              a ∈ maynardHitAssignments A B m V →
                                let Q := n.primeFactors
                                let k : ℝ := Fintype.card ι
                                let ω := affineSieveRootCount Finset.univ A B
                                let b₀ (p : ↥Q) := maynardHitFreeze m a p
                                let S :=
                                  (maynardAffineInput A B W R).filter fun r ↦
                                    (∏ i, r i) = n ∧ maynardHitRestriction A B m V r = a
                                let g (r : ι → ℕ) :=
                                  maynardHitSeedWeight A B m P V r / (sieveLocalDenom ω n : ℝ)
                                let mass (p : ↥Q) :=
                                  if p.val ∈ V then
                                    ((p.val : ℝ) / affinePrimeFactor (A m) p.val) /
                                      ((p.val : ℝ) - ω p.val)
                                  else (1 + 8 * k / p.val) / (p.val : ℝ)
                                let move (p : ↥Q) :=
                                  if p.val ∈ V then 0
                                  else
                                    Real.log p.val *
                                      if p.val ∣ affineRootBadProduct Finset.univ A B then
                                        5 / (p.val : ℝ)
                                      else 4 * k / (p.val : ℝ) ^ 2
                                |(∑ r ∈ S, g r * maynardLogSample R r) -
                                      (∑ r ∈ S, g r) *
                                        maynardLogSample R (primeAssignmentTuple b₀)| ≤
                                  (C : ℝ) / Real.log R *
                                    ∑ p : ↥Q, move p * ∏ q ∈ Finset.univ.erase p, mass q := by
  obtain ⟨C, hC⟩ := maynard_hit_fibre_freeze_error (ι := ι)
  refine ⟨C, ?_⟩
  intro A B m hAB W R n hn hnR hW hR hlarge P V hP hV a ha Q k ω b₀ S g mass move
  let d (p : ↥Q) := (p.val : ℝ) - ω p.val
  let D := (sieveLocalDenom ω n : ℝ)
  let J (p : ↥Q) := sievePrimeChoices Finset.univ A B p.val
  let f (p : ↥Q) (i : ι) := maynardHitSeedFactor A B m a p.val i
  let w (p : ↥Q) (i : ι) := if b₀ p = i then (0 : ℝ) else Real.log p.val
  let x (p : ↥Q) := ∑ i ∈ J p, |f p i|
  let y (p : ↥Q) := ∑ i ∈ J p, |f p i| * w p i
  let c := (C : ℝ) / Real.log R
  let G (r : ι → ℕ) := maynardHitSeedWeight A B m P V r
  let F (r : ι → ℕ) := maynardLogSample R r
  let z := F (primeAssignmentTuple b₀)
  have hp (p : ↥Q) : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
  have hω (p : ↥Q) : ω p.val < p.val := by
    have hw := affine_sieve_root_count_le Finset.univ A B (hp p) (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    exact (hw.trans (Finset.card_univ.trans_le hk)).trans_lt (hlarge p.val p.property)
  have hd (p : ↥Q) : 0 < d p := sub_pos.mpr (Nat.cast_lt.mpr (hω p))
  have hD : D = ∏ p, d p := by
    dsimp only [D, sieveLocalDenom]
    rw [Nat.cast_prod]
    calc
      _ = ∏ p ∈ Q, ((p : ℝ) - ω p) := Finset.prod_congr rfl fun p hp ↦ Nat.cast_sub (hω ⟨p, hp⟩).le
      _ = _ := (Finset.prod_coe_sort Q (fun p : ℕ ↦ (p : ℝ) - ω p)).symm
  have hD₀ : 0 < D := hD.symm ▸ Finset.prod_pos (fun p _ ↦ hd p)
  have hraw :
    |(∑ r ∈ S, G r * F r) - (∑ r ∈ S, G r) * z| ≤
      c * ∑ p : ↥Q, y p * ∏ q ∈ Finset.univ.erase p, x q :=
    hC A B m hAB hn hnR hW hR hlarge hP hV ha
  have hx (p : ↥Q) : 0 ≤ x p / d p :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (hd p).le
  have hy (p : ↥Q) : 0 ≤ y p / d p := by
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) ?_) (hd p).le
    dsimp only [w]
    split
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  have hm (p : ↥Q) : x p / d p ≤ mass p := by
    by_cases hpV : p.val ∈ V
    · have h := (maynard_hit_retained_freeze_mass A B m ha p hpV).1
      change x p = _ at h
      dsimp only [mass]
      rw [ite_eq_left hpV, h]
    · dsimp only [x, f, maynardHitSeedFactor, mass]
      rw [ite_eq_right hpV]
      simp only [dite_eq_right hpV]
      rw [Finset.sum_div]
      exact (maynard_hit_omitted_normalized_le A B m hAB (hp p) (hlarge _ p.property)).1
  have hmove (p : ↥Q) : y p / d p ≤ move p := by
    by_cases hpV : p.val ∈ V
    · have h := (maynard_hit_retained_freeze_mass A B m ha p hpV).2
      change y p = 0 at h
      dsimp only [move]
      rw [ite_eq_left hpV, h, zero_div]
    · dsimp only [move]
      rw [ite_eq_right hpV]
      let O (i : ι) := |maynardHitOmitted (A m) p.val (primeHitCoordinate A B m p.val (some i))|
      have hyf : y p / d p = Real.log p.val * ∑ i ∈ J p with i ≠ m, O i / d p := by
        dsimp only [y, f, w, b₀, maynardHitFreeze, maynardHitSeedFactor]
        simp only [dite_eq_right hpV]
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change
          O i * (if m = i then 0 else Real.log p.val) / d p =
            (if i ≠ m then Real.log p.val * (O i / d p) else 0)
        by_cases h : i = m
        · rw [h, ite_eq_left rfl, ite_eq_right (not_not.mpr rfl), mul_zero, zero_div]
        · rw [ite_eq_right (Ne.symm h), ite_eq_left h, mul_comm (O i), mul_div_assoc]
      rw [hyf]
      refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
      have ho := maynard_hit_omitted_normalized_le A B m hAB (hp p) (hlarge _ p.property)
      by_cases hb : p.val ∣ affineRootBadProduct Finset.univ A B
      · rw [ite_eq_left hb]
        exact ho.2.1
      · rw [ite_eq_right hb]
        exact ho.2.2 hb
  change |(∑ r ∈ S, (G r / D) * F r) - (∑ r ∈ S, G r / D) * z| ≤ _
  have he :
    (∑ r ∈ S, (G r / D) * F r) - (∑ r ∈ S, G r / D) * z =
      ((∑ r ∈ S, G r * F r) - (∑ r ∈ S, G r) * z) / D := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_div]
  rw [he, abs_div, abs_of_pos hD₀]
  refine (div_le_div_of_nonneg_right hraw hD₀.le).trans ?_
  rw [mul_div_assoc, hD, hit_marked_div_product d x y]
  refine
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
      (div_nonneg C.coe_nonneg (Real.log_natCast_nonneg _))
  exact
    mul_le_mul (hmove p) (Finset.prod_le_prod₀ (fun q _ ↦ hx q) fun q _ ↦ hm q)
      (Finset.prod_nonneg fun q _ ↦ hx q) ((hy p).trans (hmove p))

end PseudoPrime.AnalyticNumberTheory.AGP
