/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitSlice
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeSubsetReciprocal
import Mathlib.Analysis.PSeries

/-! # Replacement of the Maynard prime-hit kernel by its row sum -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The change of the normalized hit slice along a retained row costs
at most a constant times the logarithms of the primes whose assigned
coordinates change, divided by the sieve logarithm. -/
private theorem hit_slice_assignment_cost {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ {V : Finset ℕ},
        (∀ p ∈ V, p.Prime) →
          ∀ {R : ℕ},
            1 < R →
              ∀ (m : ι) (a b : ↥V → Option ι),
                let y (a : ↥V → Option ι) :=
                  maynardHitSliceIntegral m
                    (fun i ↦
                      Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R)
                |y b - y a| ≤
                  ∑ p : ↥V, if a p = b p then 0 else (C : ℝ) / Real.log R * Real.log p.val := by
  obtain ⟨C, hC⟩ := maynard_hit_slice_lipschitz (ι := ι)
  refine ⟨C, ?_⟩
  intro V hV R hR m a b y
  let l := Real.log (R : ℝ)
  let z (a : ↥V → Option ι) (i : ι) := Real.log (primeAssignmentTuple (fun p ↦ (a p).getD m) i)
  let d (p : ↥V) := if a p = b p then 0 else Real.log p.val
  have hl : 0 < l := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hpos (a : ↥V → Option ι) : (fun i ↦ z a i / l) ∈ Set.Ici 0 := fun i ↦
    div_nonneg (Real.log_natCast_nonneg _) hl.le
  have hm : ‖z b - z a‖ ≤ ∑ p, d p := by
    refine
      (prime_assignment_log_dist hV (fun p ↦ (a p).getD m) (fun p ↦ (b p).getD m)).trans
        (Finset.sum_le_sum fun p _ ↦ ?_)
    by_cases he : a p = b p
    · simp only [d, he, ite_true, le_rfl]
    · rw [show d p = Real.log p.val from ite_eq_right he]
      split
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  have hd : ‖(fun i ↦ z b i / l) - (fun i ↦ z a i / l)‖ ≤ (∑ p, d p) / l := by
    have h : (fun i ↦ z b i / l) - (fun i ↦ z a i / l) = l⁻¹ • (z b - z a) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_sub]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hl.le), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hm hl.le
  have h := lipschitzOnWith_iff_norm_sub_le.mp (hC m) (hpos b) (hpos a)
  rw [Real.norm_eq_abs] at h
  change
    |maynardHitSliceIntegral m (fun i ↦ z b i / l) -
          maynardHitSliceIntegral m (fun i ↦ z a i / l)| ≤
      _
  refine h.trans ((mul_le_mul_of_nonneg_left hd C.coe_nonneg).trans_eq ?_)
  calc
    _ = ((C : ℝ) / l) * ∑ p, d p := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      exact
        Finset.sum_congr rfl fun p _ ↦ by
          by_cases he : a p = b p
          · simp only [d, he, ite_true, mul_zero]
          · simp only [d, l, he, ite_false]

/-- On a valid retained row, the slice replacement error is a sum with
one marked moved prime. The local totient factor is the diagonal
parameter of the signed row kernel. -/
private theorem hit_slice_row_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ (A B : ι → ℕ) (m : ι) {V : Finset ℕ},
        (∀ p ∈ V, p.Prime) →
          ∀ {R : ℕ},
            1 < R →
              ∀ {a : ↥V → Option ι},
                a ∈ maynardHitAssignments A B m V →
                  let y (a : ↥V → Option ι) :=
                    maynardHitSliceIntegral m
                      (fun i ↦
                        Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R)
                  let w (p : ℕ) : ℝ := (maynardHitChoices A B m p).card
                  let φ (p : ℕ) := affinePrimeFactor (A m) p
                  |∑ b ∈ maynardHitAssignments A B m V,
                        (y b - y a) * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)| ≤
                    ∑ p : ↥V,
                      ((C : ℝ) / Real.log R * Real.log p.val) *
                        ((w p.val - 1) *
                          ∏ q ∈ Finset.univ.erase p, ((φ q.val : ℝ) + w q.val - 2)) := by
  obtain ⟨C, hC⟩ := hit_slice_assignment_cost (ι := ι)
  refine ⟨C, ?_⟩
  intro A B m V hV R hR a ha y w φ
  let J (p : ↥V) := (maynardHitChoices A B m p.val).image Option.some
  have hφ (p : ↥V) : 1 ≤ φ p.val := by
    dsimp only [φ, affinePrimeFactor]
    split
    · exact (hV p.val p.property).pos
    · exact Nat.sub_pos_of_lt (hV p.val p.property).one_lt
  have hpair (b : ↥V → Option ι) (hb : b ∈ Fintype.piFinset J) :
    (∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)) =
      ∏ p : ↥V, sieveAssignmentFactor (φ p.val) (a p) (b p) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha p)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hb p)
    rw [← hi, ← hj]
    simp only [φ, maynardHitCommonPair, sieveAssignmentFactor, Option.some.injEq]
  have hj (p : ↥V) : ((J p).card : ℝ) = w p.val := by
    simp only [J, w, Finset.card_image_of_injective _ (Option.some_injective ι)]
  have h :=
    sieve_assignment_profile_error J (fun p ↦ φ p.val) a (Fintype.mem_piFinset.mp ha) hφ y
      (fun p ↦ (C : ℝ) / Real.log R * Real.log p.val) (fun b _ ↦ hC hV hR m a b)
  simp only [hj] at h
  exact
    (le_of_eq
          (congrArg abs
            (Finset.sum_congr rfl fun b hb ↦ congrArg ((y b - y a) * ·) (hpair b hb)))).trans
      h

/-- The unmarked weight in the absolute row estimate, after division
by the retained denominator squared. -/
@[expose]
public noncomputable def maynardHitRowWeight {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι) (p : ℕ) :
    ℝ :=
  let w := ((maynardHitChoices A B m p).card : ℝ)
  let d := (p : ℝ) - affineSieveRootCount Finset.univ A B p
  w * ((affinePrimeFactor (A m) p : ℝ) + w - 2) / d ^ 2

/-- The marked absolute row weight when the coordinate at the prime
changes. Its logarithm measures the cost of that change. -/
@[expose]
public noncomputable def maynardHitMovedWeight {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (p : ℕ) : ℝ :=
  let w := ((maynardHitChoices A B m p).card : ℝ)
  let d := (p : ℝ) - affineSieveRootCount Finset.univ A B p
  w * (w - 1) * Real.log p / d ^ 2

/-- The unmarked row weight is bounded by the retained pair weight.
A marked prime instead gives a summable square-reciprocal cost. -/
private theorem hit_row_weights_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) (hbig : 2 * Fintype.card ι < p) :
    0 ≤ maynardHitRowWeight A B m p ∧
      maynardHitRowWeight A B m p ≤ maynardHitPairWeight A B m p ∧
      0 ≤ maynardHitMovedWeight A B m p ∧
      maynardHitMovedWeight A B m p ≤
        4 * (Fintype.card ι : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2) := by
  let k : ℝ := Fintype.card ι
  let w : ℝ := (maynardHitChoices A B m p).card
  let d := (p : ℝ) - affineSieveRootCount Finset.univ A B p
  let φ : ℕ := affinePrimeFactor (A m) p
  have hφ : 1 ≤ φ ∧ φ ≤ p := by
    dsimp only [φ, affinePrimeFactor]
    split
    · exact ⟨hp.pos, le_rfl⟩
    · exact ⟨Nat.sub_pos_of_lt hp.one_lt, Nat.sub_le _ _⟩
  have hw : w ≤ k := Nat.cast_le.mpr (Finset.card_le_univ _)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hω : (affineSieveRootCount Finset.univ A B p : ℝ) ≤ k :=
    Nat.cast_le.mpr
      (by
        simpa only [Finset.card_univ] using
          affine_sieve_root_count_le Finset.univ A B hp (fun i _ ↦ hAB i))
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbig' : 2 * k < p := by
    dsimp only [k]; exact_mod_cast hbig
  have hh : (p : ℝ) / 2 ≤ d := by
    dsimp only [d]; linarith only [hω, hbig']
  have hd : 0 < d := (half_pos hp₀).trans_le hh
  by_cases he : (maynardHitChoices A B m p).card = 0
  · simp only [maynardHitRowWeight, maynardHitMovedWeight, maynardHitPairWeight, he, Nat.cast_zero,
      zero_mul, mul_zero, zero_div, le_rfl, true_and]
    exact
      mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
        (div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have h₁ : 1 ≤ w := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero he)
  have hw₀ : 0 ≤ w := zero_le_one.trans h₁
  have hn : 0 ≤ (φ : ℝ) + w - 2 := by
    have hf : (1 : ℝ) ≤ φ := Nat.one_le_cast.mpr hφ.1
    linarith only [hf, h₁]
  have hrow : 0 ≤ maynardHitRowWeight A B m p := div_nonneg (mul_nonneg hw₀ hn) (sq_nonneg _)
  have hrow' : maynardHitRowWeight A B m p ≤ maynardHitPairWeight A B m p := by
    have hquot : 1 ≤ (p : ℝ) / φ := (one_le_div (Nat.cast_pos.mpr hφ.1)).mpr (Nat.cast_le.mpr hφ.2)
    calc
      _ ≤ ((p : ℝ) / φ) ^ 2 * maynardHitRowWeight A B m p :=
        le_mul_of_one_le_left hrow (one_le_pow₀ hquot)
      _ = _ := by
        change _ * (w * ((φ : ℝ) + w - 2) / d ^ 2) = ((p : ℝ) / φ / d) ^ 2 * w * ((φ : ℝ) + w - 2)
        rw [div_pow ((p : ℝ) / φ) d]
        ring
  have hm : 0 ≤ w * (w - 1) := mul_nonneg hw₀ (sub_nonneg.mpr h₁)
  refine ⟨hrow, hrow', div_nonneg (mul_nonneg hm (Real.log_natCast_nonneg _)) (sq_nonneg _), ?_⟩
  have hww : w * (w - 1) ≤ k ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hw ((sub_le_self _ zero_le_one).trans hw) (sub_nonneg.mpr h₁) hk
  change (w * (w - 1) * Real.log p) / d ^ 2 ≤ _
  calc
    _ ≤ k ^ 2 * Real.log p / ((p : ℝ) / 2) ^ 2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hww (Real.log_natCast_nonneg _))
            (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _))
          (pow_pos (half_pos hp₀) _) (pow_le_pow_left₀ (half_pos hp₀).le hh _))
    _ = _ := by
      rw [div_pow]; ring

/-- After separating the marked move, the cost of all cutoff products
has the same `k-1` harmonic power as the unmarked prime-hit weight. -/
private theorem hit_marked_rows_sum_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι),
          (∀ i, (A i).Coprime (B i)) →
            ∀ (P : Finset ℕ) (R : ℕ),
              1 ≤ R →
                (∀ p ∈ P, p.Prime ∧ 2 * Fintype.card ι < p) →
                (∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
                    ∑ p ∈ V,
                      maynardHitMovedWeight A B m p *
                        ∏ q ∈ V.erase p, maynardHitRowWeight A B m q) ≤
                  C * (1 + Real.log R) ^ (Fintype.card ι - 1) := by
  obtain ⟨K, hK, hsum⟩ := maynard_hit_pair_weights_sum_le (ι := ι)
  let c (p : ℕ) := 4 * (Fintype.card ι : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)
  have hc (p : ℕ) : 0 ≤ c p :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
      (div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have hs : Summable c := log_div_sq_summable.mul_left _
  refine ⟨(∑' p, c p) * K, mul_nonneg (tsum_nonneg hc) hK, ?_⟩
  intro A B m hAB P R hR hP
  let v := maynardHitMovedWeight A B m
  let w := maynardHitRowWeight A B m
  let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
  have hp (p : ℕ) (hp : p ∈ P) := hit_row_weights_le A B m hAB (hP p hp).1 (hP p hp).2
  have hv (p : ℕ) (hp' : p ∈ P) : 0 ≤ v p := (hp p hp').2.2.1
  have hw (p : ℕ) (hp' : p ∈ P) : 0 ≤ w p := (hp p hp').1
  have hw' : (∑ V ∈ U, ∏ p ∈ V, w p) ≤ K * (1 + Real.log R) ^ (Fintype.card ι - 1) := by
    refine le_trans ?_ (hsum A B m hAB P R hR hP)
    refine Finset.sum_le_sum fun V hV ↦ Finset.prod_le_prod₀ ?_ ?_
    · exact fun p hp' ↦ hw p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp')
    · exact fun p hp' ↦ (hp p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp')).2.1
  calc
    _ ≤ (∑ p ∈ P, v p) * (∑ V ∈ U, ∏ p ∈ V, w p) :=
      Arithmetic.prime_subset_marked_le P (fun p hp ↦ (hP p hp).1.pos) R v w hv hw
    _ ≤ (∑' p, c p) * (K * (1 + Real.log R) ^ (Fintype.card ι - 1)) :=
      mul_le_mul
        ((Finset.sum_le_sum fun p hp' ↦ (hp p hp').2.2.2).trans (hs.sum_le_tsum P (fun p _ ↦ hc p)))
        hw'
        (Finset.sum_nonneg fun V hV ↦
          Finset.prod_nonneg fun p hp' ↦
            hw p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp'))
        (tsum_nonneg hc)
    _ = _ := by rw [mul_assoc]

/-- Distribute the squared retained denominator and the number of
assignments into the local marked and unmarked factors. -/
private theorem hit_row_budget_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    (V : Finset ℕ) (c : ℝ) :
    let w (p : ℕ) : ℝ := (maynardHitChoices A B m p).card
    let d (p : ℕ) : ℝ := (p : ℝ) - affineSieveRootCount Finset.univ A B p
    let x (p : ℕ) : ℝ := (affinePrimeFactor (A m) p : ℝ) + w p - 2
    let F := ∏ p ∈ V, 1 / d p
    F ^ 2 * ((maynardHitAssignments A B m V).card : ℝ) *
        (∑ p : ↥V, (c * Real.log p.val) * ((w p.val - 1) * ∏ q ∈ Finset.univ.erase p, x q.val)) =
      c *
        ∑ p ∈ V, maynardHitMovedWeight A B m p * ∏ q ∈ V.erase p, maynardHitRowWeight A B m q := by
  intro w d x F
  let u (p : ↥V) := w p.val / d p.val ^ 2
  have hc : ((maynardHitAssignments A B m V).card : ℝ) = ∏ p : ↥V, w p.val := by
    simp only [maynardHitAssignments, Fintype.card_piFinset, Nat.cast_prod,
      Finset.card_image_of_injective _ (Option.some_injective ι), w]
  have hF : F ^ 2 * ((maynardHitAssignments A B m V).card : ℝ) = ∏ p, u p := by
    dsimp only [F]
    rw [← Finset.prod_coe_sort V (fun p ↦ 1 / d p), ← Finset.prod_pow, hc, ←
      Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [div_pow, one_pow, one_div_mul_eq_div]
  have hrow (p : ↥V) :
    (∏ q ∈ Finset.univ.erase p, u q) * (∏ q ∈ Finset.univ.erase p, x q.val) =
      ∏ q ∈ V.erase p.val, maynardHitRowWeight A B m q := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ q ∈ Finset.univ.erase p, maynardHitRowWeight A B m q.val := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        dsimp only [u, x, d, w, maynardHitRowWeight]
        rw [div_mul_eq_mul_div]
      _ = _ := prime_subtype_prod_erase V p (maynardHitRowWeight A B m)
  rw [hF, Finset.mul_sum, Finset.mul_sum, ←
    Finset.sum_coe_sort V
      (fun p ↦ c * (maynardHitMovedWeight A B m p * ∏ q ∈ V.erase p, maynardHitRowWeight A B m q))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ p), ← hrow]
  change _ = c * ((w p.val * (w p.val - 1) * Real.log p.val / d p.val ^ 2) * _)
  dsimp only [u]
  ring

/-- Freezing a retained row changes the single-set contribution by
the normalized marked-move budget. The signed row sum cancels one
copy of the retained root-count denominator. -/
private theorem hit_frozen_set_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : NNReal,
      ∀ (A B : ι → ℕ) (m : ι),
        (∀ i, (A i).Coprime (B i)) →
          ∀ {V : Finset ℕ},
            (∀ p ∈ V, p.Prime ∧ 2 * Fintype.card ι < p) →
              ∀ {R : ℕ},
                1 < R →
                  let d (p : ℕ) : ℝ := (p : ℝ) - affineSieveRootCount Finset.univ A B p
                  let w := ∏ p ∈ V, 1 / d p
                  let J := maynardHitAssignments A B m V
                  let y (a : ↥V → Option ι) :=
                    maynardHitSliceIntegral m
                      (fun i ↦
                        Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R)
                  let K (a b : ↥V → Option ι) :=
                    ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)
                  |(∑ a ∈ J, (w * y a) * ∑ b ∈ J, (w * y b) * K a b) - w * (∑ a ∈ J, y a ^ 2)| ≤
                    (C : ℝ) / Real.log R *
                      ∑ p ∈ V,
                        maynardHitMovedWeight A B m p *
                          ∏ q ∈ V.erase p, maynardHitRowWeight A B m q := by
  obtain ⟨C, hC⟩ := hit_slice_row_error (ι := ι)
  refine ⟨C, ?_⟩
  intro A B m hAB V hV R hR d w J y K
  let φ (p : ℕ) := affinePrimeFactor (A m) p
  let b (p : ℕ) : ℝ := (maynardHitChoices A B m p).card
  let x (p : ℕ) : ℝ := (φ p : ℝ) + b p - 2
  let z := ∏ p ∈ V, d p
  let S := ∑ a ∈ J, y a * ∑ b ∈ J, y b * K a b
  let T := ∑ a ∈ J, y a ^ 2
  let M :=
    ∑ p : ↥V,
      ((C : ℝ) / Real.log R * Real.log p.val) * ((b p.val - 1) * ∏ q ∈ Finset.univ.erase p, x q.val)
  have hprime (p : ℕ) (hp : p ∈ V) : p.Prime := (hV p hp).1
  have hd (p : ℕ) (hp : p ∈ V) : 0 < d p := by
    have hω := affine_sieve_root_count_le Finset.univ A B (hprime p hp) (fun i _ ↦ hAB i)
    have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    exact
      sub_pos.mpr (Nat.cast_lt.mpr ((hω.trans (Finset.card_univ.trans_le hk)).trans_lt (hV p hp).2))
  have hz : 0 < z := Finset.prod_pos hd
  have hw : w * z = 1 := by
    dsimp only [w, z]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp ↦ by rw [one_div, inv_mul_cancel₀ (hd p hp).ne']
  have hk (a : ↥V → Option ι) (ha : a ∈ J) : (∑ b ∈ J, K a b) = z := by
    have he := maynard_hit_row_sum A B m hAB V hprime ha
    rw [sieveLocalDenom, Nat.primeFactors_prod hprime, Nat.cast_prod] at he
    refine he.trans (Finset.prod_congr rfl fun p hp ↦ ?_)
    have hω := affine_sieve_root_count_le Finset.univ A B (hprime p hp) (fun i _ ↦ hAB i)
    have hk' : Fintype.card ι ≤ 2 * Fintype.card ι := by
      rw [two_mul]; exact Nat.le_add_right _ _
    exact Nat.cast_sub ((hω.trans (Finset.card_univ.trans_le hk')).trans (hV p hp).2.le)
  have hrow : S - z * T = ∑ a ∈ J, y a * ∑ b ∈ J, (y b - y a) * K a b := by
    dsimp only [S, T]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← hk a ha]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hb : |S - z * T| ≤ (J.card : ℝ) * M := by
    rw [hrow, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have hya : |y a| ≤ 1 :=
      maynard_hit_slice_abs_le m
        (fun i ↦ div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hya).trans (hC A B m hprime hR ha)
  have hs : (∑ a ∈ J, (w * y a) * ∑ b ∈ J, (w * y b) * K a b) = w ^ 2 * S := by
    dsimp only [S]
    simp only [Finset.mul_sum, pow_two]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hwt : w ^ 2 * (z * T) = w * T := by rw [pow_two, mul_assoc w w, ← mul_assoc w z, hw, one_mul]
  rw [hs, ← hwt, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
      (by
        simpa only [w, J, M, x, φ, b, d, mul_assoc] using
          hit_row_budget_factor A B m V ((C : ℝ) / Real.log R))

/-- The diagonal hit main term after replacing the signed pair kernel
by its row sum. Each retained assignment contributes a squared unit
slice with one retained root-count denominator. -/
@[expose]
public noncomputable def maynardHitFrozenMain {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) : ℝ :=
  let P := maynardHitPrimeSupport (Fintype.card ι) W R
  let ω := affineSieveRootCount Finset.univ A B
  ∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
    (∏ p ∈ V, 1 / ((p : ℝ) - ω p)) *
      ∑ a ∈ maynardHitAssignments A B m V,
        maynardHitSliceIntegral m
            (fun i ↦ Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R) ^
          2

/-- The signed prime-hit quadratic form differs from the diagonal
slice sum by one inverse sieve logarithm times the harmonic size of the
retained sets. The constant is independent of the affine data. -/
public theorem maynard_hit_unit_frozen_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι) (W R : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            1 < R →
            |maynardHitUnitMain A B W R m - maynardHitFrozenMain A B W R m| ≤
              C / Real.log R * (1 + Real.log R) ^ (Fintype.card ι - 1) := by
  obtain ⟨C, hC⟩ := hit_frozen_set_error (ι := ι)
  obtain ⟨M, hM, hsum⟩ := hit_marked_rows_sum_le (ι := ι)
  refine ⟨(C : ℝ) * M, mul_nonneg C.coe_nonneg hM, ?_⟩
  intro A B m W R hAB hR
  let P := maynardHitPrimeSupport (Fintype.card ι) W R
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 * Fintype.card ι < p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2.2⟩
  have hB (V : Finset ℕ) (hV : V ∈ P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R) :
    ∀ p ∈ V, p.Prime ∧ 2 * Fintype.card ι < p := fun p hp ↦
    hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp)
  have hn : 0 ≤ (C : ℝ) / Real.log R := div_nonneg C.coe_nonneg (Real.log_natCast_nonneg _)
  unfold maynardHitUnitMain maynardHitFrozenMain
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun V hV ↦ hC A B m hAB (hB V hV) hR).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hsum A B m hAB P R (Nat.le_of_lt hR) hP) hn).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.AGP
