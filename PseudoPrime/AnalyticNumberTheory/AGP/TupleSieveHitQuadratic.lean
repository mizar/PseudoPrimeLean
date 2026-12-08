/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitIntegralError

/-! # Quadratic integral comparison for the Maynard prime-hit main term -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The prime set supporting all admissible seed tuples, obtained by
removing the small primes and the prime divisors of the initial modulus
from the ambient primes up to the sieve cutoff. -/
@[expose]
public noncomputable def maynardHitPrimeSupport (k W R : ℕ) : Finset ℕ :=
  ((Finset.range (R + 1)).filter Nat.Prime).filter fun p ↦ W.Coprime p ∧ 2 * k < p

/-- Every prime of an affine seed belongs to the canonical hit support. -/
public theorem maynard_hit_input_prime_support {ι : Type*} [Fintype ι] {A B r : ι → ℕ} {W R : ℕ}
    (hr : r ∈ maynardAffineInput A B W R) :
    (∏ i, r i).primeFactors ⊆ maynardHitPrimeSupport (Fintype.card ι) W R := by
  classical
  obtain ⟨_, _, hR, hlarge, hW⟩ := Finset.mem_filter.mp hr
  have hc : W.Coprime (∏ i, r i) := Nat.coprime_prod_right_iff.mpr (fun i _ ↦ (hW i).1)
  intro p hp
  obtain ⟨hprime, hd, hne⟩ := Nat.mem_primeFactors.mp hp
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans hR
  exact
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩,
        hc.of_dvd_right hd, hlarge p hp⟩

/-- An absent prime gives no active coordinate in a squarefree seed. -/
private theorem hit_coordinate_absent {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Squarefree (∏ i, r i)) {p : ℕ} (hp : p ∉ (∏ i, r i).primeFactors) :
    tuplePrimeCoordinate r p = none := by
  have he : ¬∃ i, p ∈ (r i).primeFactors := fun ⟨i, hi⟩ ↦
    hp (Nat.primeFactors_mono (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) hr.ne_zero hi)
  rw [tuplePrimeCoordinate, dite_eq_right he]

/-- Prime enlargements that contain all the input factors leave the
transformed coefficient unchanged. All added omitted factors equal one. -/
public theorem maynard_hit_coeff_mono_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (W R : ℕ) {P T V : Finset ℕ} (hPT : P ⊆ T)
    (hP : ∀ r ∈ maynardAffineInput A B W R, (∏ i, r i).primeFactors ⊆ P) (a : ↥V → Option ι) :
    maynardHitProfileCoeff A B W R m P V a = maynardHitProfileCoeff A B W R m T V a := by
  unfold maynardHitProfileCoeff
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  congr 1
  rw [maynardHitSeedWeight, maynardHitSeedWeight]
  refine congrArg (_ * ·) (Finset.prod_subset ?_ ?_)
  · exact fun p hp ↦
      Finset.mem_sdiff.mpr ⟨hPT (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  · intro p hp hn
    have hr' := (Finset.mem_filter.mp hr).1
    have ha : p ∉ (∏ i, r i).primeFactors := fun hf ↦
      hn (Finset.mem_sdiff.mpr ⟨hP r hr' hf, (Finset.mem_sdiff.mp hp).2⟩)
    rw [hit_coordinate_absent (hit_input_support hr').1 ha, primeHitCoordinate, maynardHitOmitted]

/-- The coefficient vanishes when the retained set contains an
unsupported prime or has product greater than the sieve cutoff. -/
private theorem hit_coeff_eq_zero_off {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    (W R : ℕ) (P V : Finset ℕ) (hP : ∀ r ∈ maynardAffineInput A B W R, (∏ i, r i).primeFactors ⊆ P)
    (hne : ¬(V ⊆ P ∧ (∏ p ∈ V, p) ≤ R)) (a : ↥V → Option ι) :
    maynardHitProfileCoeff A B W R m P V a = 0 := by
  unfold maynardHitProfileCoeff
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr' := (Finset.mem_filter.mp hr).1
  have hs := hit_input_support hr'
  have hV : ¬V ⊆ (∏ i, r i).primeFactors := by
    intro h
    have hd : (∏ p ∈ V, p) ∣ ∏ i, r i := by
      rw [← Nat.prod_primeFactors_of_squarefree hs.1]
      exact Finset.prod_dvd_prod_of_subset _ _ id h
    exact hne ⟨h.trans (hP r hr'), (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.1.ne_zero) hd).trans hs.2⟩
  obtain ⟨p, hp, hpa⟩ := Finset.not_subset.mp hV
  rw [maynardHitSeedWeight, Finset.prod_eq_zero hp ?_, zero_mul, mul_zero]
  rw [hit_coordinate_absent hs.1 hpa, primeHitCoordinate, maynardHitRetained]

/-- Restrict the actual prime-hit main term to the supported retained
sets of product at most `R`. The coefficient can use the canonical
support in place of the full ambient set of primes. -/
public theorem maynard_hit_main_supported {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W v R : ℕ) (m : ι) (T : Finset ℕ) (hAB : ∀ i, (A i).Coprime (B i))
    (hv : (A m * v + B m).Coprime W) :
    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
    let coeff := maynardAffineCoeff A B W R
    let C := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
    let P := maynardHitPrimeSupport (Fintype.card ι) W R
    let J := maynardHitAssignments A B m
    let z := maynardHitProfileCoeff A B W R m P
    (∑ d ∈ D,
        ∑ e ∈ D,
          coeff d * coeff e *
            ((tuplePairRoot Finset.univ A B d e W v).elim 0
              (affinePrimeMain (A m) (B m) T (tuplePairModulus Finset.univ W d e)))) =
      C *
        ∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
          ∑ a ∈ J V,
            z V a * ∑ b ∈ J V, z V b * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p) := by
  intro D coeff C P J z
  let P₀ := (Finset.range (R + 1)).filter Nat.Prime
  have hsub : P ⊆ P₀ := Finset.filter_subset _ _
  have hz (V : Finset ℕ) (a : ↥V → Option ι) : maynardHitProfileCoeff A B W R m P₀ V a = z V a :=
    (maynard_hit_coeff_mono_eq A B m W R hsub (fun _ ↦ maynard_hit_input_prime_support) a).symm
  rw [maynard_hit_main_profile A B W v R m T hAB hv]
  change
    C *
        (∑ V ∈ P₀.powerset,
          ∑ a ∈ J V,
            maynardHitProfileCoeff A B W R m P₀ V a *
              ∑ b ∈ J V,
                maynardHitProfileCoeff A B W R m P₀ V b *
                  ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)) =
      _
  simp only [hz]
  refine congrArg (C * ·) (Finset.sum_subset ?_ ?_).symm
  · intro V hV
    exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1).trans hsub)
  · intro V _ hn
    have hV : ¬(V ⊆ P ∧ (∏ p ∈ V, p) ≤ R) := fun h ↦
      hn (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h.2⟩)
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [show z V a = 0 from
        hit_coeff_eq_zero_off A B m W R P V (fun _ ↦ maynard_hit_input_prime_support) hV a,
      zero_mul]

/-- A uniform pointwise approximation to the coefficients changes
their finite quadratic form by at most its absolute kernel mass
times the coefficient error and the sum of the two size bounds. -/
public theorem maynard_hit_pair_approx_le {σ : Type*} (J : Finset σ) (f g : σ → ℝ) (κ : σ → σ → ℝ)
    {B ε : ℝ} (hg : ∀ a ∈ J, |g a| ≤ B) (he : ∀ a ∈ J, |f a - g a| ≤ ε) :
    |(∑ a ∈ J, f a * ∑ b ∈ J, f b * κ a b) - (∑ a ∈ J, g a * ∑ b ∈ J, g b * κ a b)| ≤
      (ε * (2 * B + ε)) * ∑ a ∈ J, ∑ b ∈ J, |κ a b| := by
  have hf (a : σ) (ha : a ∈ J) : |f a| ≤ B + ε := by
    calc
      _ = |g a + (f a - g a)| := congrArg abs (by ring)
      _ ≤ |g a| + |f a - g a| := abs_add_le _ _
      _ ≤ _ := add_le_add (hg a ha) (he a ha)
  have hpoint (a b : σ) (ha : a ∈ J) (hb : b ∈ J) :
    |f a * (f b * κ a b) - g a * (g b * κ a b)| ≤ (ε * (2 * B + ε)) * |κ a b| := by
    have h :
      f a * (f b * κ a b) - g a * (g b * κ a b) =
        ((f a - g a) * f b + g a * (f b - g b)) * κ a b := by
      ring
    rw [h, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ε * (B + ε) + B * ε :=
        add_le_add (mul_le_mul (he a ha) (hf b hb) (abs_nonneg _) ((abs_nonneg _).trans (he a ha)))
          (mul_le_mul (hg a ha) (he b hb) (abs_nonneg _) ((abs_nonneg _).trans (hg a ha)))
      _ = _ := by ring
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun b hb ↦ hpoint a b ha hb

/-- The absolute row of the common-prime kernel on its permitted
choices. The diagonal entry is nonnegative at every prime. -/
private theorem hit_pair_local_abs_row {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ) (m : ι)
    {p : ℕ} (hp : p.Prime) {i : ι} (hi : i ∈ maynardHitChoices A B m p) :
    (∑ j ∈ (maynardHitChoices A B m p).image Option.some,
        |maynardHitCommonPair (A m) p (some i) j|) =
      (affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2 := by
  have hφ : 1 ≤ affinePrimeFactor (A m) p := by
    rw [affinePrimeFactor]
    split
    · exact hp.pos
    · exact Nat.sub_pos_of_lt hp.one_lt
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  calc
    _ = ∑ j ∈ maynardHitChoices A B m p, |sieveAssignmentFactor (affinePrimeFactor (A m) p) i j| :=
      by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j
      · rw [maynardHitCommonPair, sieveAssignmentFactor, ite_eq_left h, ite_eq_left h]
      · rw [maynardHitCommonPair, sieveAssignmentFactor, ite_eq_right h, ite_eq_right h]
    _ = _ := sieve_assignment_abs_sum _ hi hφ

/-- The absolute mass of the common-prime pair kernel factors into local
absolute row sums multiplied by the number of possible row choices. -/
public theorem maynard_hit_pair_abs_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (m : ι) (V : Finset ℕ) (hV : ∀ p ∈ V, p.Prime) :
    (∑ a ∈ maynardHitAssignments A B m V,
        ∑ b ∈ maynardHitAssignments A B m V,
          |∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)|) =
      ∏ p ∈ V,
        ((maynardHitChoices A B m p).card : ℝ) *
          ((affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2) := by
  let J (p : ↥V) := (maynardHitChoices A B m p.val).image Option.some
  let D (p : ℕ) := (affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2
  have hrow (a : ↥V → Option ι) (ha : a ∈ Fintype.piFinset J) :
    (∑ b ∈ Fintype.piFinset J, |∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)|) =
      ∏ p : ↥V, D p.val := by
    simp only [Finset.abs_prod]
    rw [← Finset.prod_univ_sum J (fun p b ↦ |maynardHitCommonPair (A m) p.val (a p) b|)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp ha p)
    rw [← he]
    exact hit_pair_local_abs_row A B m (hV p.val p.property) hi
  change
    (∑ a ∈ Fintype.piFinset J,
        ∑ b ∈ Fintype.piFinset J, |∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)|) =
      _
  rw [Finset.sum_congr rfl hrow]
  calc
    _ = ∑ a ∈ Fintype.piFinset J, ∏ p : ↥V, D p.val := rfl
    _ = ∏ p : ↥V, ∑ _ ∈ J p, D p.val := (Finset.prod_univ_sum J (fun p _ ↦ D p.val)).symm
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, J,
        Finset.card_image_of_injective _ (Option.some_injective ι)]
      exact Finset.prod_coe_sort V (fun p ↦ ((maynardHitChoices A B m p).card : ℝ) * D p)

/-- Replace the coefficient of each supported retained assignment in
the prime-hit main term by its one-coordinate integral. The error is a
sum over retained prime sets weighted by the exact absolute pair mass. -/
public theorem maynard_hit_main_integral_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C K M : ℝ,
      0 ≤ C ∧
        0 ≤ K ∧
          0 ≤ M ∧
            ∀ (A B : ι → ℕ) (W v R : ℕ) (m : ι) (T : Finset ℕ),
              (∀ i, (A i).Coprime (B i)) →
                (A m * v + B m).Coprime W →
                  1 < R →
                    let D := maynardDivisorTuples (maynardAffineInput A B W R) R
                    let coeff := maynardAffineCoeff A B W R
                    let N := ((A m).totient : ℝ) / (((A m) * W).totient : ℝ) * T.card
                    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
                    let P := maynardHitPrimeSupport (Fintype.card ι) W R
                    let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
                    let L (V : Finset ℕ) := R / (∏ p ∈ V, p)
                    let ω := affineSieveRootCount Finset.univ A B
                    let J := maynardHitAssignments A B m
                    let pair (V : Finset ℕ) (a b : ↥V → Option ι) :=
                      ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)
                    let ρ (V : Finset ℕ) :=
                      ∏ p ∈ V, ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)
                    let E (V : Finset ℕ) := P₀.filter fun p ↦ ¬(p ∈ P \ V ∧ ¬p ∣ A m)
                    let J₀ (V : Finset ℕ) :=
                      ∏ p ∈ P₀, if p ∈ P \ V ∧ ¬p ∣ A m then (1 : ℝ) else 1 - 1 / (p : ℝ)
                    let Z (V : Finset ℕ) (a : ↥V → Option ι) :=
                      ρ V * J₀ V *
                        ∫ t in 0..Real.log (L V),
                          maynardHitLogSlice R m (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m))
                            t
                    let ε (V : Finset ℕ) :=
                      ρ V *
                        (C / Real.log R *
                            (1 +
                              ∑ p ∈ P \ V with p ∣ affineRootBadProduct Finset.univ A B,
                                Real.log p / (p : ℝ)) *
                            (1 + Real.log (L V)) +
                          K * Real.exp (∑ p ∈ E V, 1 / (p : ℝ)) *
                            (M + ∑ p ∈ E V, Real.log p / (p : ℝ)))
                    let mass (V : Finset ℕ) :=
                      ∏ p ∈ V,
                        ((maynardHitChoices A B m p).card : ℝ) *
                          ((affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2)
                    |(∑ d ∈ D,
                            ∑ e ∈ D,
                              coeff d * coeff e *
                                ((tuplePairRoot Finset.univ A B d e W v).elim 0
                                  (affinePrimeMain (A m) (B m) T
                                    (tuplePairModulus Finset.univ W d e)))) -
                          N * ∑ V ∈ U, ∑ a ∈ J V, Z V a * ∑ b ∈ J V, Z V b * pair V a b| ≤
                      N * ∑ V ∈ U, (ε V * (2 * (ρ V * Real.log (L V)) + ε V)) * mass V := by
  obtain ⟨C, K, M, hC, hK, hM, happrox⟩ := maynard_hit_integral_error_le (ι := ι)
  refine ⟨C, K, M, hC, hK, hM, ?_⟩
  intro A B W v R m T hAB hv hR D coeff N P₀ P U L ω J pair ρ E J₀ Z ε mass
  let z := maynardHitProfileCoeff A B W R m P
  have hsub : P ⊆ P₀ := Finset.filter_subset _ _
  have hprime (p : ℕ) (hp : p ∈ P₀) : p.Prime := (Finset.mem_filter.mp hp).2
  have hsupport (p : ℕ) (hp : p ∈ P) : p.Prime ∧ W.Coprime p ∧ 2 * Fintype.card ι < p :=
    ⟨hprime p (hsub hp), (Finset.mem_filter.mp hp).2⟩
  have hN : 0 ≤ N :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hJ (V : Finset ℕ) : 0 ≤ J₀ V ∧ J₀ V ≤ 1 := by
    have hf (p : ℕ) (hp : p ∈ P₀) :
      (if p ∈ P \ V ∧ ¬p ∣ A m then (1 : ℝ) else 1 - 1 / (p : ℝ)) ∈ Set.Icc 0 1 := by
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (hprime p hp).pos
        exact
          ⟨sub_nonneg.mpr ((div_le_one hpos).mpr (Nat.one_le_cast.mpr (hprime p hp).pos)),
            sub_le_self _ (div_nonneg zero_le_one hpos.le)⟩
    exact
      ⟨Finset.prod_nonneg (fun p hp ↦ (hf p hp).1),
        Finset.prod_le_one₀ (fun p hp ↦ (hf p hp).1) (fun p hp ↦ (hf p hp).2)⟩
  have hpoint (V : Finset ℕ) (hV : V ∈ U) :
    |(∑ a ∈ J V, z V a * ∑ b ∈ J V, z V b * pair V a b) -
          ∑ a ∈ J V, Z V a * ∑ b ∈ J V, Z V b * pair V a b| ≤
      (ε V * (2 * (ρ V * Real.log (L V)) + ε V)) * mass V := by
    obtain ⟨hVm, hVR⟩ := Finset.mem_filter.mp hV
    have hVP := Finset.mem_powerset.mp hVm
    have hρ : 0 ≤ ρ V := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      obtain ⟨hp', _, hlarge⟩ := hsupport p (hVP hp)
      have hω := affine_sieve_root_count_le Finset.univ A B hp' (fun i _ ↦ hAB i)
      have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
        rw [two_mul]; exact Nat.le_add_right _ _
      have ht : ω p < p := (hω.trans (Finset.card_univ.trans_le hk)).trans_lt hlarge
      exact
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (sub_nonneg.mpr (Nat.cast_le.mpr ht.le))
    have hZ (a : ↥V → Option ι) (_ : a ∈ J V) : |Z V a| ≤ ρ V * Real.log (L V) := by
      let r := primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)
      let f := maynardHitLogSlice R m r
      have hL := Real.log_natCast_nonneg (L V)
      have hlog := (Real.log_pos (Nat.one_lt_cast.mpr hR)).le
      have hi : |∫ t in 0..Real.log (L V), f t| ≤ Real.log (L V) := by
        have hb :=
          intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := Real.log (L V))
            (f := f)
            (fun x hx ↦ by
              rw [Set.uIoc_of_le hL] at hx
              rw [Real.norm_eq_abs]
              refine
                maynard_profile_abs_le
                  (fun i ↦ add_nonneg (div_nonneg (Real.log_natCast_nonneg _) hlog) ?_)
              split
              · exact div_nonneg hx.1.le hlog
              · exact le_rfl)
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL, one_mul] using hb
      change |ρ V * J₀ V * ∫ t in 0..Real.log (L V), f t| ≤ _
      rw [abs_mul, abs_of_nonneg (mul_nonneg hρ (hJ V).1)]
      exact
        (mul_le_mul_of_nonneg_left hi (mul_nonneg hρ (hJ V).1)).trans
          (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL (hJ V).2) hρ)
    have he (a : ↥V → Option ι) (ha : a ∈ J V) : |z V a - Z V a| ≤ ε V := by
      have hc (p : ℕ) (hp : p.Prime) (hle : p ≤ L V) : p ∈ P₀ :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle.trans (Nat.div_le_self _ _))), hp⟩
      exact
        happrox A B m hAB hR hsupport hVP hVR hsub hprime hc
          (fun _ ↦ maynard_hit_input_prime_support) ha
    have hm : (∑ a ∈ J V, ∑ b ∈ J V, |pair V a b|) = mass V :=
      maynard_hit_pair_abs_mass A B m V (fun p hp ↦ (hsupport p (hVP hp)).1)
    rw [← hm]
    exact maynard_hit_pair_approx_le _ _ _ _ hZ he
  rw [maynard_hit_main_supported A B W v R m T hAB hv]
  change
    |N * (∑ V ∈ U, ∑ a ∈ J V, z V a * ∑ b ∈ J V, z V b * pair V a b) -
          N * ∑ V ∈ U, ∑ a ∈ J V, Z V a * ∑ b ∈ J V, Z V b * pair V a b| ≤
      _
  rw [← mul_sub, abs_mul, abs_of_nonneg hN, ← Finset.sum_sub_distrib]
  exact
    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpoint)) hN

end PseudoPrime.AnalyticNumberTheory.AGP
