/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitQuadratic
import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveEulerBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeSubsetReciprocal
import Mathlib.Analysis.PSeries

/-! # Harmonic bound for the retained Maynard prime-hit weight -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- A prime retained in the hit main term has this local weight after
multiplying the absolute pair mass by the square of the retained
coefficient. It depends only on the local root counts and hit slope. -/
@[expose]
public noncomputable def maynardHitPairWeight {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (p : ℕ) : ℝ :=
  (((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - affineSieveRootCount Finset.univ A B p)) ^ 2 *
    ((maynardHitChoices A B m p).card : ℝ) *
    ((affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2)

/-- The hit coordinate itself is never an eligible retained coordinate. -/
private theorem hit_choices_card_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι) (p : ℕ) :
    (maynardHitChoices A B m p).card ≤ Fintype.card ι - 1 := by
  classical
  have hs : maynardHitChoices A B m p ⊆ Finset.univ.erase m := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
    intro h
    subst i
    exact (Finset.mem_filter.mp hi).2 (Nat.ModEq.refl _)
  simpa only [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ] using
    Finset.card_le_card hs

/-- On `[0,1]`, the fifth power of `1+x` has linear excess at most
`31x`, by factoring the difference of fifth powers. -/
private theorem hit_fifth_power_le {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    (1 + x) ^ 5 ≤ 1 + 31 * x := by
  let y : ℝ := 1 + x
  have hy : 0 ≤ y := add_nonneg zero_le_one hx
  have h₂ : y ≤ 2 := by
    dsimp only [y]; linarith only [h1]
  have hpow (n : ℕ) : y ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hy h₂ _
  have hs : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 ≤ 31 := by
    have h4 := hpow 4
    have h3 := hpow 3
    have h2 := hpow 2
    norm_num only [Nat.reducePow] at h4 h3 h2
    linarith only [h4, h3, h2, h₂]
  calc
    _ = 1 + x * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) := by
      dsimp only [y]; ring
    _ ≤ 1 + x * 31 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hx)
    _ = _ := by ring

/-- The local retained weight is nonnegative and has a harmonic leading
bound with `k-1` coordinates. The excess is square-reciprocal with a
constant depending only on the total tuple length `k`. -/
public theorem maynard_hit_pair_weight_le {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (hAB : ∀ i, (A i).Coprime (B i)) {p : ℕ} (hp : p.Prime) (hlarge : 2 * Fintype.card ι < p) :
    let k : ℝ := Fintype.card ι
    0 ≤ maynardHitPairWeight A B m p ∧
      maynardHitPairWeight A B m p ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) / p + 62 * k ^ 2 * (1 / (p : ℝ) ^ 2) := by
  intro k
  let f : ℝ := affinePrimeFactor (A m) p
  let w : ℝ := (maynardHitChoices A B m p).card
  let ω : ℝ := affineSieveRootCount Finset.univ A B p
  let d : ℝ := (p : ℝ) - ω
  let x : ℝ := 2 * k / p
  let k' : ℝ := (Fintype.card ι - 1 : ℕ)
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hk₁ : 1 ≤ k := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨m⟩)
  have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
  have hk' : 0 ≤ k' := Nat.cast_nonneg _
  have hkk : k' ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hw : w ≤ k' := Nat.cast_le.mpr (hit_choices_card_le A B m p)
  have hω : ω ≤ k :=
    Nat.cast_le.mpr
      (by
        simpa only [Finset.card_univ] using
          affine_sieve_root_count_le Finset.univ A B hp (fun i _ ↦ hAB i))
  have hlarge' : 2 * k < p := by
    dsimp only [k]; exact_mod_cast hlarge
  have hflo : (p : ℝ) - 1 ≤ f := by
    dsimp only [f, affinePrimeFactor]
    split
    · exact sub_le_self _ zero_le_one
    · rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hfhi : f ≤ p := by
    dsimp only [f, affinePrimeFactor]
    split
    · exact le_rfl
    · exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have hf : 0 < f := (sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)).trans_le hflo
  have hd : 0 < d := by
    dsimp only [d]; linarith only [hω, hlarge', hk₀]
  have hfh : (p : ℝ) / 2 ≤ f := by linarith only [hp₂, hflo]
  have hdh : (p : ℝ) / 2 ≤ d := by
    dsimp only [d]; linarith only [hω, hlarge']
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num only) hk₀) hp₀.le
  have hx₁ : x ≤ 1 := (div_le_one hp₀).mpr hlarge'.le
  have hfrac {z : ℝ} (hz : 0 < z) (hhalf : (p : ℝ) / 2 ≤ z) (hgap : (p : ℝ) - z ≤ k) :
    (p : ℝ) / z ≤ 1 + x := by
    have h : ((p : ℝ) - z) / z ≤ x := by
      calc
        _ ≤ k / z := div_le_div_of_nonneg_right hgap hz.le
        _ ≤ k / ((p : ℝ) / 2) := div_le_div_of_nonneg_left hk₀ (half_pos hp₀) hhalf
        _ = x := by
          dsimp only [x]; rw [div_div_eq_mul_div, mul_comm]
    rw [sub_div, div_self hz.ne'] at h
    linarith only [h]
  have hfd := hfrac hf hfh (by linarith only [hflo, hk₁])
  have hdd :=
    hfrac hd hdh
      (by
        dsimp only [d]; linarith only [hω])
  by_cases hnone : (maynardHitChoices A B m p).card = 0
  · simp only [maynardHitPairWeight, hnone, Nat.cast_zero, mul_zero, zero_mul]
    exact
      ⟨le_rfl,
        add_nonneg (div_nonneg hk' hp₀.le)
          (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _))
            (div_nonneg zero_le_one (sq_nonneg _)))⟩
  have hw₁ : 1 ≤ w := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hnone)
  have hn : 0 ≤ f + w - 2 := by linarith only [hflo, hp₂, hw₁]
  change 0 ≤ ((p : ℝ) / f / d) ^ 2 * w * (f + w - 2) ∧ _ ≤ _
  refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hw₁)) hn, ?_⟩
  have hn' : (f + w - 2) / (p : ℝ) ≤ 1 + x := by
    apply (div_le_iff₀ hp₀).mpr
    rw [add_mul, one_mul, show x * p = 2 * k by exact div_mul_cancel₀ _ hp₀.ne']
    linarith only [hfhi, hw, hkk, hk₀]
  have h1x : 0 ≤ 1 + x := add_nonneg zero_le_one hx
  calc
    _ = w / (p : ℝ) * ((f + w - 2) / p * ((p : ℝ) / f) ^ 2 * ((p : ℝ) / d) ^ 2) := by
      change ((p : ℝ) / f / d) ^ 2 * w * (f + w - 2) = _
      calc
        _ = ((p : ℝ) ^ 2 * w * (f + w - 2)) / (f ^ 2 * d ^ 2) := by
          rw [div_div, div_pow, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
        _ = _ := by
          symm
          rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
          rw [show
              w * ((f + w - 2) * (p : ℝ) ^ 2 * (p : ℝ) ^ 2) =
                ((p : ℝ) ^ 2 * w * (f + w - 2)) * ((p : ℝ) * p)
              by ring]
          rw [show (p : ℝ) * ((p : ℝ) * f ^ 2 * d ^ 2) = (f ^ 2 * d ^ 2) * ((p : ℝ) * p) by ring]
          exact mul_div_mul_right _ _ (mul_ne_zero hp₀.ne' hp₀.ne')
    _ ≤ k' / (p : ℝ) * ((1 + x) * (1 + x) ^ 2 * (1 + x) ^ 2) := by
      refine mul_le_mul (div_le_div_of_nonneg_right hw hp₀.le) ?_ ?_ (div_nonneg hk' hp₀.le)
      · exact
          mul_le_mul
            (mul_le_mul hn' (pow_le_pow_left₀ (div_nonneg hp₀.le hf.le) hfd 2) (sq_nonneg _) h1x)
            (pow_le_pow_left₀ (div_nonneg hp₀.le hd.le) hdd 2) (sq_nonneg _)
            (mul_nonneg h1x (sq_nonneg _))
      · exact mul_nonneg (mul_nonneg (div_nonneg hn hp₀.le) (sq_nonneg _)) (sq_nonneg _)
    _ = k' / (p : ℝ) * (1 + x) ^ 5 := by ring
    _ ≤ k' / (p : ℝ) * (1 + 31 * x) :=
      mul_le_mul_of_nonneg_left (hit_fifth_power_le hx hx₁) (div_nonneg hk' hp₀.le)
    _ = k' / (p : ℝ) + (62 * (k' * k)) * (1 / (p : ℝ) ^ 2) := by
      dsimp only [x]; ring
    _ ≤ _ := by
      refine
        add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one (sq_nonneg _)))
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkk hk₀) (by norm_num only)

/-- Summing the retained weights up to the squarefree product cutoff
grows as the `(k-1)`st power of the harmonic logarithm. The constant
does not depend on the affine coefficients, the cutoff, or the prime set. -/
public theorem maynard_hit_pair_weights_sum_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι),
          (∀ i, (A i).Coprime (B i)) →
            ∀ (P : Finset ℕ) (R : ℕ),
              1 ≤ R →
                (∀ p ∈ P, p.Prime ∧ 2 * Fintype.card ι < p) →
                (∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R, ∏ p ∈ V, maynardHitPairWeight A B m p) ≤
                  C * (1 + Real.log R) ^ (Fintype.card ι - 1) := by
  let k := Fintype.card ι
  let c (p : ℕ) := (62 * (k : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2)
  have hc (p : ℕ) : 0 ≤ c p :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (div_nonneg zero_le_one (sq_nonneg _))
  have hs : Summable c := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  refine ⟨Real.exp (∑' p, c p), Real.exp_nonneg _, fun A B m hAB P R hR hP ↦ ?_⟩
  refine
    le_trans ?_ (Arithmetic.prime_subset_corrected_le P (fun p hp ↦ (hP p hp).1) hR (k - 1) c hc hs)
  refine Finset.sum_le_sum fun V hV ↦ Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    obtain ⟨hprime, hlarge⟩ := hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp)
    exact (maynard_hit_pair_weight_le A B m hAB hprime hlarge).1
  · intro p hp
    obtain ⟨hprime, hlarge⟩ := hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 hp)
    exact (maynard_hit_pair_weight_le A B m hAB hprime hlarge).2

/-- Factoring out the square of the retained coefficient moves its
local denominators into the exact absolute mass of the pair kernel. -/
private theorem hit_pair_retained_weight_prod {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (V : Finset ℕ) :
    (∏ p ∈ V,
            ((p : ℝ) / affinePrimeFactor (A m) p) /
              ((p : ℝ) - affineSieveRootCount Finset.univ A B p)) ^
          2 *
        (∏ p ∈ V,
          ((maynardHitChoices A B m p).card : ℝ) *
            ((affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2)) =
      ∏ p ∈ V, maynardHitPairWeight A B m p := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [maynardHitPairWeight, mul_assoc]

/-- A uniform bound for the three excluded-prime charges reduces the
prime-hit main error to a scalar bound. Summing the retained kernel
uses `k-1` harmonic coordinates, where `k` is the tuple length. -/
public theorem maynard_hit_main_error_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C K M F : ℝ,
      0 ≤ C ∧
        0 ≤ K ∧
          0 ≤ M ∧
            0 ≤ F ∧
              ∀ (A B : ι → ℕ) (W v R : ℕ) (m : ι) (T : Finset ℕ),
                (∀ i, (A i).Coprime (B i)) →
                  (A m * v + B m).Coprime W →
                    1 < R →
                      ∀ B₁ B₂ B₃ : ℝ,
                        0 ≤ B₁ →
                          0 ≤ B₂ →
                            0 ≤ B₃ →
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
                                    maynardHitLogSlice R m
                                      (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)) t
                              (∀ V ∈ U,
                                  (∑ p ∈ P \ V with p ∣ affineRootBadProduct Finset.univ A B,
                                        Real.log p / (p : ℝ)) ≤
                                      B₁ ∧
                                    (∑ p ∈ E V, 1 / (p : ℝ)) ≤ B₂ ∧
                                    (∑ p ∈ E V, Real.log p / (p : ℝ)) ≤ B₃) →
                                let Δ := C * (1 + B₁) + K * Real.exp B₂ * (M + B₃)
                                |(∑ d ∈ D,
                                        ∑ e ∈ D,
                                          coeff d * coeff e *
                                            ((tuplePairRoot Finset.univ A B d e W v).elim 0
                                              (affinePrimeMain (A m) (B m) T
                                                (tuplePairModulus Finset.univ W d e)))) -
                                      N *
                                        ∑ V ∈ U, ∑ a ∈ J V, Z V a * ∑ b ∈ J V, Z V b * pair V a b| ≤
                                  N *
                                    ((Δ * (2 * Real.log R + Δ)) *
                                      (F * (1 + Real.log R) ^ (Fintype.card ι - 1))) := by
  obtain ⟨C, K, M, hC, hK, hM, hhit⟩ := maynard_hit_main_integral_error (ι := ι)
  obtain ⟨F, hF, hsum⟩ := maynard_hit_pair_weights_sum_le (ι := ι)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num only)
  let C' := C * (1 + 1 / Real.log 2)
  have hC' : 0 ≤ C' := mul_nonneg hC (add_nonneg zero_le_one (div_nonneg zero_le_one hlog2.le))
  refine ⟨C', K, M, F, hC', hK, hM, hF, ?_⟩
  intro A B W v R m T hAB hv hR B₁ B₂ B₃ hB₁ hB₂ hB₃ D coeff N P₀ P U L ω J pair ρ E J₀ Z hB Δ
  let d (V : Finset ℕ) :=
    C / Real.log R *
        (1 + ∑ p ∈ P \ V with p ∣ affineRootBadProduct Finset.univ A B, Real.log p / (p : ℝ)) *
        (1 + Real.log (L V)) +
      K * Real.exp (∑ p ∈ E V, 1 / (p : ℝ)) * (M + ∑ p ∈ E V, Real.log p / (p : ℝ))
  let mass (V : Finset ℕ) :=
    ∏ p ∈ V,
      ((maynardHitChoices A B m p).card : ℝ) *
        ((affinePrimeFactor (A m) p : ℝ) + (maynardHitChoices A B m p).card - 2)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hlog2R : Real.log (2 : ℝ) ≤ Real.log R :=
    Real.log_le_log (by norm_num only) (Nat.cast_le.mpr (Nat.succ_le_of_lt hR))
  have hN : 0 ≤ N :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hΔ : 0 ≤ Δ :=
    add_nonneg (mul_nonneg hC' (add_nonneg zero_le_one hB₁))
      (mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) (add_nonneg hM hB₃))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 * Fintype.card ι < p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2.2⟩
  have hgeom (V : Finset ℕ) (hV : V ∈ U) :
    ρ V * d V * (2 * (ρ V * Real.log (L V)) + ρ V * d V) * mass V ≤
      Δ * (2 * Real.log R + Δ) * ∏ p ∈ V, maynardHitPairWeight A B m p := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
    have hL₀ : 0 < L V := by
      have hpos : 0 < ∏ p ∈ V, p := Finset.prod_pos fun p hp ↦ (hP p (hsub hp)).1.pos
      have hL : 1 ≤ L V :=
        (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [one_mul] using (Finset.mem_filter.mp hV).2)
      exact hL
    have hLR : Real.log (L V : ℕ) ≤ Real.log R :=
      Real.log_le_log (Nat.cast_pos.mpr hL₀) (Nat.cast_le.mpr (Nat.div_le_self _ _))
    have hlogL : 0 ≤ Real.log (L V) := Real.log_natCast_nonneg _
    obtain ⟨h₁, h₂, h₃⟩ := hB V hV
    have hd : d V ≤ Δ := by
      dsimp only [d, Δ]
      refine add_le_add ?_ ?_
      · rw [mul_right_comm (C / Real.log R)]
        have hdiv : (1 + Real.log (L V)) / Real.log R ≤ 1 + 1 / Real.log 2 := by
          rw [add_div, add_comm 1]
          exact
            add_le_add (div_le_div_of_nonneg_left zero_le_one hlog2 hlog2R)
              ((div_le_one hlogR).mpr hLR)
        have he :
          C / Real.log R * (1 + Real.log (L V)) = C * ((1 + Real.log (L V)) / Real.log R) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
        rw [he]
        exact
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv hC) (add_le_add le_rfl h₁)
            (add_nonneg zero_le_one
              (Finset.sum_nonneg fun p _ ↦
                div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)))
            hC'
      · exact
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hK) (add_le_add le_rfl h₃)
            (add_nonneg hM
              (Finset.sum_nonneg fun p _ ↦
                div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)))
            (mul_nonneg hK (Real.exp_nonneg _))
    have hd₀ : 0 ≤ d V := by
      dsimp only [d]
      refine
          add_nonneg
            (mul_nonneg (mul_nonneg (div_nonneg hC hlogR.le) (add_nonneg zero_le_one ?_))
              (add_nonneg zero_le_one hlogL))
            (mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) (add_nonneg hM ?_)) <;>
        exact Finset.sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hfac : ρ V ^ 2 * mass V = ∏ p ∈ V, maynardHitPairWeight A B m p :=
      hit_pair_retained_weight_prod A B m V
    calc
      _ = (d V * (2 * Real.log (L V) + d V)) * (ρ V ^ 2 * mass V) := by ring
      _ ≤ _ := by
        rw [hfac]
        exact
          mul_le_mul_of_nonneg_right
            (mul_le_mul hd (add_le_add (mul_le_mul_of_nonneg_left hLR (by norm_num only)) hd)
              (add_nonneg (mul_nonneg (by norm_num only) hlogL) hd₀) hΔ)
            (Finset.prod_nonneg fun p hp ↦
              (maynard_hit_pair_weight_le A B m hAB (hP p (hsub hp)).1 (hP p (hsub hp)).2).1)
  refine (hhit A B W v R m T hAB hv hR).trans (mul_le_mul_of_nonneg_left ?_ hN)
  calc
    _ ≤ ∑ V ∈ U, Δ * (2 * Real.log R + Δ) * ∏ p ∈ V, maynardHitPairWeight A B m p :=
      Finset.sum_le_sum hgeom
    _ = _ := by rw [← Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hsum A B m hAB P R (Nat.le_of_lt hR) hP)
        (mul_nonneg hΔ (add_nonneg (mul_nonneg (by norm_num only) hlogR.le) hΔ))

/-- Uniformly in the retained set, the prime-hit charges are bounded
by a small-prime prefix and the logarithm of the product of the
initial modulus, slopes, determinants, and retained primes. The last
factor has size at most the sieve cutoff. -/
public theorem maynard_hit_excluded_prime_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : ι → ℕ) (m : ι) {W R H : ℕ} (hW : W ≠ 0) (hD : affineRootBadProduct Finset.univ A B ≠ 0)
    (hH : 1 < H) (hk : 2 * Fintype.card ι ≤ H) :
    let D := affineRootBadProduct Finset.univ A B
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let P := maynardHitPrimeSupport (Fintype.card ι) W R
    let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
    let E (V : Finset ℕ) := P₀.filter fun p ↦ ¬(p ∈ P \ V ∧ ¬p ∣ A m)
    let small := (Finset.range (H + 1)).filter Nat.Prime
    let S := Real.log (W * D : ℕ) + Real.log R
    let B₁ := (∑ p ∈ small, Real.log p / (p : ℝ)) + S / H
    let B₂ := (∑ p ∈ small, 1 / (p : ℝ)) + (S / H) / Real.log H
    ∀ V ∈ U,
      (∑ p ∈ P \ V with p ∣ D, Real.log p / (p : ℝ)) ≤ B₁ ∧
        (∑ p ∈ E V, 1 / (p : ℝ)) ≤ B₂ ∧ (∑ p ∈ E V, Real.log p / (p : ℝ)) ≤ B₁ := by
  intro D P₀ P U E small S B₁ B₂ V hV
  let n := ∏ p ∈ V, p
  let W' := W * n
  let Q := W' * D
  let E' := ((Finset.range (2 * Fintype.card ι + 1)).filter Nat.Prime) ∪ Q.primeFactors
  have hsub : P ⊆ P₀ := Finset.filter_subset _ _
  have hVP : V ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
  have hn : 0 < n := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp (hsub (hVP hp))).2.pos
  have hW' : W' ≠ 0 := mul_ne_zero hW hn.ne'
  obtain ⟨hgood, h1, h2⟩ := maynard_exceptional_prime_bounds A B hW' hD hH hk
  have hQ : Real.log (Q : ℕ) ≤ S := by
    have he : Q = W * D * n := by
      dsimp only [Q, W']; rw [mul_right_comm]
    rw [he, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (mul_ne_zero hW hD)) (Nat.cast_ne_zero.mpr hn.ne')]
    exact
      add_le_add le_rfl
        (Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Finset.mem_filter.mp hV).2))
  have hE : E V ⊆ E' := by
    intro p hp
    obtain ⟨hp₀, hbad⟩ := Finset.mem_filter.mp hp
    by_contra hnot
    have hprime := (Finset.mem_filter.mp hp₀).2
    obtain ⟨hlarge, hc, hd⟩ := hgood p hprime hnot
    have hA : A m ∣ D := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem A (Finset.mem_univ m)) _
    have hpV : p ∉ V := fun hpV ↦
      (hprime.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_mul_left n W)).symm)
        (Finset.dvd_prod_of_mem id hpV)
    exact
      hbad
        ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hp₀, hc.of_dvd_left (dvd_mul_right W n), hlarge⟩, hpV⟩,
          fun h ↦ hd (h.trans hA)⟩
  have hM : ((P \ V).filter (fun p ↦ p ∣ D)) ⊆ E' := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    by_contra hnot
    exact (hgood p (Finset.mem_filter.mp (hsub (Finset.mem_sdiff.mp hp).1)).2 hnot).2.2 hd
  have hH₀ : 0 ≤ (H : ℝ) := Nat.cast_nonneg _
  have hlogH := (Real.log_pos (Nat.one_lt_cast.mpr hH)).le
  have hb₁ : (∑ p ∈ E', Real.log p / (p : ℝ)) ≤ B₁ :=
    h2.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hQ hH₀))
  have hb₂ : (∑ p ∈ E', 1 / (p : ℝ)) ≤ B₂ :=
    h1.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hQ hH₀) hlogH))
  refine ⟨?_, ?_, ?_⟩
  · exact
      (Finset.sum_le_sum_of_subset_of_nonneg hM
            (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans
        hb₁
  · exact
      (Finset.sum_le_sum_of_subset_of_nonneg hE
            (fun p _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg p))).trans
        hb₂
  · exact
      (Finset.sum_le_sum_of_subset_of_nonneg hE
            (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans
        hb₁

/-- Supply the uniform prime-hit error budget using an auxiliary
prime cutoff and the logarithms of the affine exceptional product,
the initial modulus and the sieve cutoff. No retained-set bound is
required from the caller. -/
public theorem maynard_hit_main_modulus_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C K M F : ℝ,
      0 ≤ C ∧
        0 ≤ K ∧
          0 ≤ M ∧
            0 ≤ F ∧
              ∀ (A B : ι → ℕ) (W v R : ℕ) (m : ι) (T : Finset ℕ),
                (∀ i, (A i).Coprime (B i)) →
                  (A m * v + B m).Coprime W →
                    1 < R →
                      W ≠ 0 →
                        affineRootBadProduct Finset.univ A B ≠ 0 →
                          ∀ {H : ℕ},
                            1 < H →
                              2 * Fintype.card ι ≤ H →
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
                                let J₀ (V : Finset ℕ) :=
                                  ∏ p ∈ P₀,
                                    if p ∈ P \ V ∧ ¬p ∣ A m then (1 : ℝ) else 1 - 1 / (p : ℝ)
                                let Z (V : Finset ℕ) (a : ↥V → Option ι) :=
                                  ρ V * J₀ V *
                                    ∫ t in 0..Real.log (L V),
                                      maynardHitLogSlice R m
                                        (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)) t
                                let small := (Finset.range (H + 1)).filter Nat.Prime
                                let S :=
                                  Real.log (W * affineRootBadProduct Finset.univ A B : ℕ) +
                                    Real.log R
                                let B₁ := (∑ p ∈ small, Real.log p / (p : ℝ)) + S / H
                                let B₂ := (∑ p ∈ small, 1 / (p : ℝ)) + (S / H) / Real.log H
                                let B₃ := B₁
                                let Δ := C * (1 + B₁) + K * Real.exp B₂ * (M + B₃)
                                |(∑ d ∈ D,
                                        ∑ e ∈ D,
                                          coeff d * coeff e *
                                            ((tuplePairRoot Finset.univ A B d e W v).elim 0
                                              (affinePrimeMain (A m) (B m) T
                                                (tuplePairModulus Finset.univ W d e)))) -
                                      N *
                                        ∑ V ∈ U, ∑ a ∈ J V, Z V a * ∑ b ∈ J V, Z V b * pair V a b| ≤
                                  N *
                                    ((Δ * (2 * Real.log R + Δ)) *
                                      (F * (1 + Real.log R) ^ (Fintype.card ι - 1))) := by
  obtain ⟨C, K, M, F, hC, hK, hM, hF, h⟩ := maynard_hit_main_error_uniform (ι := ι)
  refine ⟨C, K, M, F, hC, hK, hM, hF, ?_⟩
  intro A B W v R m T hAB hv hR hW hD H hH hk D coeff N P₀ P U L ω J pair ρ J₀ Z small S B₁ B₂ B₃ Δ
  have hS : 0 ≤ S := add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hslice : 0 ≤ S / (H : ℝ) := div_nonneg hS (Nat.cast_nonneg _)
  have hB₁ : 0 ≤ B₁ :=
    add_nonneg
      (Finset.sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
      hslice
  have hB₂ : 0 ≤ B₂ :=
    add_nonneg (Finset.sum_nonneg fun p _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg hslice (Real.log_natCast_nonneg _))
  exact
    h A B W v R m T hAB hv hR B₁ B₂ B₃ hB₁ hB₂ hB₁
      (maynard_hit_excluded_prime_bounds A B m hW hD hH hk)

end PseudoPrime.AnalyticNumberTheory.AGP
