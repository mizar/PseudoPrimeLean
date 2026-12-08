/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveRemainder
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogHarmonicMesh
public import Mathlib.Data.Nat.Dist

/-! # The harmonic integral and exceptional primes for the Maynard diagonal -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Squaring the concrete profile preserves Lipschitz continuity on the
unit cube. Its values have absolute value at most one there. -/
private theorem maynard_profile_sq_lipschitz {ι : Type*} [Fintype ι] :
    ∃ C : NNReal, LipschitzOnWith C (fun t : ι → ℝ ↦ maynardProfile t ^ 2) (Set.Icc 0 1) := by
  obtain ⟨C, hC⟩ := maynard_profile_lipschitz (ι := ι)
  refine ⟨2 * C, lipschitzOnWith_iff_norm_sub_le.mpr (fun x hx y hy ↦ ?_)⟩
  have hxy := lipschitzOnWith_iff_norm_sub_le.mp hC hx hy
  have hsum : |maynardProfile x + maynardProfile y| ≤ 2 := by
    have h := add_le_add (maynard_profile_abs_le hx.1) (maynard_profile_abs_le hy.1)
    simpa only [one_add_one_eq_two] using (abs_add_le _ _).trans h
  rw [Real.norm_eq_abs] at hxy
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, NNReal.coe_mul, NNReal.coe_ofNat]
  calc
    _ ≤ 2 * ((C : ℝ) * ‖x - y‖) :=
      mul_le_mul hsum hxy (abs_nonneg _) (by norm_num only)
    _ = _ := by ring

/-- Clipping nonnegative coordinates at one preserves the profile:
if a coordinate exceeds one, both points lie outside its nonzero region. -/
private theorem maynard_profile_clamp {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : 0 ≤ x) :
    maynardProfile (fun i ↦ min (x i) 1) = maynardProfile x := by
  classical
  by_cases h : x ≤ 1
  · exact congrArg maynardProfile (funext fun i ↦ min_eq_left (h i))
  · obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ 1 := not_forall.mp h
    have hl : (1 : ℝ) ≤ ∑ j, x j :=
      (le_of_not_ge hi).trans (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i))
    have hr : (1 : ℝ) ≤ ∑ j, min (x j) 1 := by
      have h1 : min (x i) 1 = 1 := min_eq_right (le_of_not_ge hi)
      exact h1.symm.trans_le
        (Finset.single_le_sum (fun j _ ↦ le_min (hx j) zero_le_one) (Finset.mem_univ i))
    simp only [maynardProfile, maynard_cutoff_zero hl, maynard_cutoff_zero hr, zero_mul]

/-- The profile is Lipschitz on the nonnegative orthant with a constant
depending only on the index type. Clipping at one reduces the argument
to the unit cube and is nonexpansive in the coordinate sup norm. -/
public theorem maynard_profile_lipschitz_nonneg {ι : Type*} [Fintype ι] :
    ∃ K : NNReal, LipschitzOnWith K (maynardProfile (ι := ι)) (Set.Ici 0 : Set (ι → ℝ)) := by
  obtain ⟨K, hK⟩ := maynard_profile_lipschitz (ι := ι)
  refine ⟨K, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  let c (z : ι → ℝ) (i : ι) := min (z i) 1
  have hc (z : ι → ℝ) (hz : 0 ≤ z) : c z ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ le_min (hz i) zero_le_one, fun i ↦ min_le_right _ _⟩
  have hd : ‖c x - c y‖ ≤ ‖x - y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    change ‖min (x i) 1 - min (y i) 1‖ ≤ _
    have hi : ‖(x - y) i‖ ≤ ‖x - y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mp le_rfl i
    rw [Real.norm_eq_abs]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hi) (by
        rw [sub_self, abs_zero]; exact norm_nonneg _))
  have h := lipschitzOnWith_iff_norm_sub_le.mp hK (hc x hx) (hc y hy)
  rw [maynard_profile_clamp x hx, maynard_profile_clamp y hy] at h
  exact h.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)

/-- The squared profile is Lipschitz for the coordinate sum of distances
on the nonnegative orthant. Clipping a coordinate at one preserves the
value because the profile vanishes at the boundary of the simplex. -/
public theorem maynard_profile_sq_l1 {ι : Type*} [Fintype ι] :
    ∃ K : NNReal, ∀ (x y : ι → ℝ), 0 ≤ x → 0 ≤ y →
      |maynardProfile x ^ 2 - maynardProfile y ^ 2| ≤ K * ∑ i, |x i - y i| := by
  obtain ⟨K, hK⟩ := maynard_profile_sq_lipschitz (ι := ι)
  refine ⟨K, fun x y hx hy ↦ ?_⟩
  let c (z : ι → ℝ) (i : ι) := min (z i) 1
  have hc (z : ι → ℝ) (hz : 0 ≤ z) : c z ∈ Set.Icc 0 1 :=
    ⟨fun i ↦ le_min (hz i) zero_le_one, fun i ↦ min_le_right _ _⟩
  have hd : ‖c x - c y‖ ≤ ∑ i, |x i - y i| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i - y i))).mpr
      fun i ↦ ?_
    change |min (x i) 1 - min (y i) 1| ≤ _
    refine (abs_min_sub_min_le_max _ _ _ _).trans ((max_le le_rfl ?_).trans ?_)
    · rw [sub_self, abs_zero]
      exact abs_nonneg _
    · exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ i)
  have h := lipschitzOnWith_iff_norm_sub_le.mp hK (hc x hx) (hc y hy)
  rw [Real.norm_eq_abs, maynard_profile_clamp x hx, maynard_profile_clamp y hy] at h
  exact h.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)

/-- The integral of the squared profile over its nonnegative unit cube.
The profile vanishes outside its simplex in the cube. -/
@[expose] public noncomputable def maynardProfileIntegral (ι : Type*) [Fintype ι] : ℝ :=
  ∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), maynardProfile x ^ 2

/-- The arithmetically unrestricted diagonal box sum approximates the
squared-profile integral. The product cutoff can be inserted because
the profile vanishes when the total logarithmic coordinate reaches one. -/
public theorem maynard_base_harmonic_integral {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal, ∀ N : ℕ, 0 < N →
      let R := N + 1
      let δ := 1 / Real.log (R : ℝ)
      |(∑ r ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 N) with (∏ i, r i) ≤ R,
          maynardLogSample R r ^ 2 / ((∏ i, r i : ℕ) : ℝ)) / (Real.log R) ^ Fintype.card ι -
        maynardProfileIntegral ι| ≤
          ((1 + δ) ^ Fintype.card ι - 1) + (K : ℝ) * δ := by
  obtain ⟨K, hK⟩ := maynard_profile_sq_lipschitz (ι := ι)
  refine ⟨K, fun N hN ↦ ?_⟩
  intro R δ
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 N)
  let z (j : ι → Fin N) (i : ι) := (j i).val + 1
  have hf (r : ι → ℕ) (hr : r ∈ D) (h : ¬ (∏ i, r i) ≤ R) :
      maynardLogSample R r ^ 2 / ((∏ i, r i : ℕ) : ℝ) = 0 := by
    rw [maynardLogSample, maynard_profile_eq_zero_of_prod (Nat.succ_lt_succ hN)
      (fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr i)).1) (le_of_lt (lt_of_not_ge h)),
      zero_pow (by decide : 2 ≠ 0), zero_div]
  have hbox :
      (∑ r ∈ D with (∏ i, r i) ≤ R, maynardLogSample R r ^ 2 / ((∏ i, r i : ℕ) : ℝ)) =
        ∑ r ∈ D, maynardLogSample R r ^ 2 / ((∏ i, r i : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    by_cases h : (∏ i, r i) ≤ R
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hf r hr h]
  have hindex :
      (∑ j : ι → Fin N, maynardLogSample R (z j) ^ 2 / ((∏ i, z j i : ℕ) : ℝ)) =
        ∑ r ∈ D, maynardLogSample R r ^ 2 / ((∏ i, r i : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ z j) (fun j _ ↦ ?_)
      (fun j _ j' _ h ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
        ⟨Nat.succ_pos _, (j i).isLt⟩
    · funext i
      exact Fin.ext (Nat.add_right_cancel (congrFun h i))
    · have hr' (i : ι) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr i)
      refine ⟨fun i ↦ ⟨r i - 1, Nat.sub_lt_of_pos_le (by decide : 0 < 1) (hr' i).1 |>.trans_le
        (hr' i).2⟩, Finset.mem_univ _, ?_⟩
      exact funext fun i ↦ Nat.sub_add_cancel (hr' i).1
  have hsum :
      (∑ j : ι → Fin N,
        maynardProfile (fun i ↦ Arithmetic.logMeshPoint N (j i).val) ^ 2 *
          ∏ i, Arithmetic.logMeshHarmonic N (j i).val) =
        (∑ j : ι → Fin N, maynardLogSample R (z j) ^ 2 / ((∏ i, z j i : ℕ) : ℝ)) /
          (Real.log R) ^ Fintype.card ι := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Arithmetic.logMeshHarmonic, Arithmetic.logMeshPoint, maynardLogSample, z, R,
      Nat.cast_add, Nat.cast_one, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Nat.cast_prod]
    ring
  have hb (t : ι → ℝ) (ht : t ∈ Set.Icc 0 1) : |maynardProfile t ^ 2| ≤ 1 := by
    rw [abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (maynard_profile_abs_le ht.1) _
  have h := Arithmetic.log_mesh_harmonic_integral hN zero_le_one hK hb
  dsimp only at h
  have hi : (∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1), maynardProfile x ^ 2) =
      maynardProfileIntegral ι := by
    exact MeasureTheory.setIntegral_congr_set (MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ : ι ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (f := (0 : ι → ℝ)) (g := (1 : ι → ℝ)))
  rw [hsum, hindex, hi] at h
  rw [hbox]
  simpa only [R, δ, Nat.cast_add, Nat.cast_one, one_mul] using h

/-- For a squarefree product the local denominator is the product
of the coordinate denominators. The global squarefreeness enforces
coprimality at each step of splitting off a coordinate. -/
private theorem sieve_local_denom_prod {ι : Type*} (I : Finset ι) (ω : ℕ → ℕ) (r : ι → ℕ)
    (hr : Squarefree (∏ i ∈ I, r i)) :
    sieveLocalDenom ω (∏ i ∈ I, r i) = ∏ i ∈ I, sieveLocalDenom ω (r i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sieveLocalDenom, Nat.primeFactors_one]
  | insert i I hi ih =>
    rw [Finset.prod_insert hi] at hr
    have hsq : Squarefree (∏ j ∈ I, r j) := hr.squarefree_of_dvd (dvd_mul_left _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      sieve_local_denom_mul ω (Nat.coprime_of_squarefree_mul hr), ih hsq]

/-- The diagonal weight factors by coordinate on the actual affine
input. This exposes the coordinate multiplicative weights to the
comparison with unrestricted product harmonic sums. -/
public theorem maynard_diagonal_weight_coords {ι : Type*} [Fintype ι]
    {A B r : ι → ℕ} {W R : ℕ} (hr : r ∈ maynardAffineInput A B W R) :
    let ω := affineSieveRootCount Finset.univ A B
    maynardLogSample R r ^ 2 / (sieveLocalDenom ω (∏ i, r i) : ℝ) =
      maynardLogSample R r ^ 2 * ∏ i, (1 : ℝ) / sieveLocalDenom ω (r i) := by
  classical
  intro ω
  have hsq : Squarefree (∏ i, r i) := (Finset.mem_filter.mp hr).2.1
  rw [sieve_local_denom_prod Finset.univ ω r hsq, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_const_one, div_eq_mul_one_div]

/-- If two affine forms vanish at the same residue, their cross products
agree modulo the prime. Eliminating the common parameter proves the
congruence without any invertibility assumption. -/
public theorem affine_cross_modEq_of_root {p a b c d t : ℕ}
    (h₁ : p ∣ a * t + b) (h₂ : p ∣ c * t + d) :
    a * d ≡ c * b [MOD p] := by
  have h₁' := (Nat.modEq_zero_iff_dvd.mpr h₁).mul_left c
  have h₂' := (Nat.modEq_zero_iff_dvd.mpr h₂).mul_left a
  have h := h₂'.trans h₁'.symm
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm a c t] at h
  exact h.add_left_cancel' (c * (a * t))

/-- At a prime where all slopes are invertible and the pairwise cross
products differ, every coordinate gets its own root. This identifies the
local diagonal factor at primes away from the slope and determinant
divisors. -/
public theorem sieve_prime_choices_of_nondeg {ι : Type*} (I : Finset ι) (A B : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hA : ∀ i ∈ I, (A i).Coprime p)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ A i * B j ≡ A j * B i [MOD p]) :
    sievePrimeChoices I A B p = I := by
  classical
  refine Finset.Subset.antisymm (Finset.filter_subset _ _) fun i hi ↦ ?_
  obtain ⟨t, ht⟩ := affine_root_exists (B := B i) hp.ne_zero (hA i hi)
  have hm := (Nat.mod_modEq t p).mul_left (A i) |>.add_right (B i)
  have hu := Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr ht))
  obtain ⟨j, hj, hju, hs⟩ := sieve_root_index_exists (I := I)
    (L := fun i n ↦ A i * n + B i) ⟨i, hi, hu⟩
  have hji : j = i := by
    by_contra h
    exact hsep i hi j hj (Ne.symm h) (affine_cross_modEq_of_root hu hju)
  exact Finset.mem_filter.mpr ⟨hi, t % p, Finset.mem_range.mpr (Nat.mod_lt t hp.pos), hji ▸ hs⟩

/-- Away from the degeneracy congruences, the local root count is the
number of forms. The root-count denominator then uses `p - k`. -/
public theorem affine_sieve_root_count_of_nondeg {ι : Type*} (I : Finset ι) (A B : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hA : ∀ i ∈ I, (A i).Coprime p)
    (hB : ∀ i ∈ I, (A i).Coprime (B i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ A i * B j ≡ A j * B i [MOD p]) :
    affineSieveRootCount I A B p = I.card := by
  rw [← sieve_prime_choices_card I A B hp hB, sieve_prime_choices_of_nondeg I A B hp hA hsep]

/-- The product of slopes and non-diagonal absolute cross differences.
All primes at which the generic root count can fail divide this product. -/
@[expose] public def affineRootBadProduct {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A B : ι → ℕ) : ℕ :=
  (∏ i ∈ I, A i) *
    ∏ u ∈ I.offDiag, Nat.dist (A u.1 * B u.2) (A u.2 * B u.1)

/-- Positive slopes and distinct cross products give a positive bad-prime
product, so its exceptional prime set is finite. -/
public theorem affine_root_bad_product_pos {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A B : ι → ℕ) (hA : ∀ i ∈ I, 0 < A i)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i * B j ≠ A j * B i) :
    0 < affineRootBadProduct I A B := by
  refine Nat.mul_pos (Finset.prod_pos hA) (Finset.prod_pos fun u hu ↦ ?_)
  obtain ⟨hi, hj, hij⟩ := Finset.mem_offDiag.mp hu
  exact Nat.dist_pos_of_ne (hsep u.1 hi u.2 hj hij)

/-- At every prime outside the bad-prime product the diagonal uses the
generic root count `I.card`. The assertion is uniform in the size of
the coefficients and identifies the arithmetic exceptional set. -/
public theorem affine_root_count_of_not_dvd {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A B : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hB : ∀ i ∈ I, (A i).Coprime (B i)) (hbad : ¬ p ∣ affineRootBadProduct I A B) :
    affineSieveRootCount I A B p = I.card := by
  refine affine_sieve_root_count_of_nondeg I A B hp (fun i hi ↦ ?_) hB (fun i hi j hj hij h ↦ ?_)
  · apply (hp.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    exact hbad ((h.trans (Finset.dvd_prod_of_mem A hi)).trans (dvd_mul_right _ _))
  · have hd : p ∣ Nat.dist (A i * B j) (A j * B i) := by
      rcases le_total (A i * B j) (A j * B i) with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle]
        exact (Nat.modEq_iff_dvd' hle).mp h
      · rw [Nat.dist_eq_sub_of_le_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp h.symm
    have he := Finset.dvd_prod_of_mem
      (fun u : ι × ι ↦ Nat.dist (A u.1 * B u.2) (A u.2 * B u.1))
      ((Finset.mem_offDiag (x := (i, j))).mpr ⟨hi, hj, hij⟩)
    exact hbad ((hd.trans he).trans (dvd_mul_left _ _))

end PseudoPrime.AnalyticNumberTheory.AGP
