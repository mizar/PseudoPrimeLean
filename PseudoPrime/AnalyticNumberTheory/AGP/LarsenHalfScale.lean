/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSmallConductor
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalHalfScaleBudget
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.UnconditionalLogRightZeros

/-! # The small-conductor half-scale explicit formula for the Larsen sieve -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- In the right half of the critical strip, the inverse quadratic ordinate
weight is at most the inverse-square resolvent norm centered at three halves. -/
private theorem ordinate_weight_le_shift (z : ℂ) (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 1) :
    1 / (1 + z.im ^ 2) ≤ ‖(((3 / 2 : ℝ) : ℂ) - z)⁻¹‖ ^ 2 := by
  have hb : 0 < (3 / 2 : ℝ) - z.re := by linarith only [hhi]
  have hsq : ((3 / 2 : ℝ) - z.re) ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ hb.le zero_le_one).mpr (by linarith only [hlo])
      _ = _ := one_pow 2
  have he : Complex.normSq (((3 / 2 : ℝ) : ℂ) - z) = (3 / 2 - z.re) ^ 2 + z.im ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_sub, neg_mul_neg, pow_two]
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, he, ← one_div]
  exact
    one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg _))
      (add_le_add hsq le_rfl)

/-- Bound the quadratic ordinate weight of a finite right-strip packet of
a primitive nonprincipal character by its unconditional shifted zero mass.
The divisor multiplicities are nonnegative, so the full shifted sum bounds the packet. -/
private theorem right_ordinate_mass_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (S : Finset ℂ) (hre : ∀ ρ ∈ S, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1) :
    (∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) / (1 + ρ.im ^ 2)) ≤
      2 *
        (12 + DirichletLFunction.LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log q +
          DirichletLFunction.LogFreeDensity.genusMassCenter * (Real.log 4 + 1)) := by
  have hinv : χ⁻¹ ≠ 1 := fun h ↦ hne (inv_eq_one.mp h)
  have hs :=
    DirichletLFunction.LogFreeDensity.summable_genusInvSq hq hne hp hinv (s := ((3 / 2 : ℝ) : ℂ))
      (by norm_num only [Complex.ofReal_re])
  have hpos (ρ : ℂ) : 0 ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    rw [DirichletLFunction.completed_divisor_eq_orderNat hne, Int.cast_natCast]
    exact Nat.cast_nonneg _
  refine
    ((Finset.sum_le_sum fun ρ hρ ↦ ?_).trans
          (hs.sum_le_tsum S (fun ρ _ ↦ mul_nonneg (hpos ρ) (sq_nonneg _)))).trans
      (DirichletLFunction.completed_genusMass_3_2_bound hq hp hne hinv)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (ordinate_weight_le_shift ρ (hre ρ hρ).1 (hre ρ hρ).2) (hpos ρ)

/-- The conductor-independent part of the genus mass bound at three halves,
used in the regularized right-strip budget. -/
private noncomputable def larsenGenusCoeff : ℝ :=
  12 +
    (DirichletLFunction.LogFreeDensity.genusMassShift +
        DirichletLFunction.LogFreeDensity.genusMassCenter) *
      (Real.log 4 + 1)

/-- For a right-strip packet whose scale powers are at most `B`, bound its
regularized half-scale contribution using the shifted zero mass. -/
private theorem right_regularized_sum_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {y B : ℝ} (hy : 2 ≤ y)
    (hB : 0 ≤ B) (S : Finset ℂ) (hre : ∀ ρ ∈ S, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hpow : ∀ ρ ∈ S, y ^ ρ.re ≤ B) :
    (∑ ρ ∈ S, ‖DirichletLFunction.regularizedLogHalfZeroTerm χ y ρ‖) ≤
      (8 * B + 4 * Real.log 2) * (2 * (larsenGenusCoeff + Real.log q)) := by
  let M (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  have hmass := right_ordinate_mass_le hq hp hne S hre
  have hmass' : (∑ ρ ∈ S, M ρ / (1 + ρ.im ^ 2)) ≤ 2 * (larsenGenusCoeff + Real.log q) := by
    dsimp only [larsenGenusCoeff]
    linarith only [hmass]
  have hcoef : 0 ≤ 8 * B + 4 * Real.log 2 :=
    add_nonneg (mul_nonneg (by norm_num only) hB)
      (mul_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only)))
  calc
    _ ≤ ∑ ρ ∈ S, (8 * B + 4 * Real.log 2) * (M ρ / (1 + ρ.im ^ 2)) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hM : 0 ≤ M ρ := by
        dsimp only [M]
        rw [DirichletLFunction.completed_divisor_eq_orderNat hne, Int.cast_natCast]
        exact Nat.cast_nonneg _
      calc
        _ ≤ (8 * y ^ ρ.re + 4 * Real.log 2) * M ρ / (1 + ρ.im ^ 2) :=
          DirichletLFunction.norm_regularHalfTerm_le_right_re hne hy (hre ρ hρ).1 (hre ρ hρ).2
        _ ≤ _ := by
          rw [← mul_div_assoc]
          have hpow' := mul_le_mul_of_nonneg_left (hpow ρ hρ) (by norm_num only : (0 : ℝ) ≤ 8)
          exact
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add hpow' le_rfl) hM)
              (add_nonneg zero_le_one (sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmass' hcoef

/-- The small-conductor half-scale error at scale `y` and distribution endpoint
`X`. It adds the right-strip Landau–Page bound, the left strip, the high-ordinate
tail at cutoff `H+1`, and the arithmetic remainder for conductor `q`. -/
public noncomputable def larsenHalfError (X y : ℝ) (q H : ℕ) : ℝ :=
  (8 * (X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X))) + 4 * Real.log 2) *
      (2 * (larsenGenusCoeff + Real.log q)) +
    ((3 * DirichletLFunction.localMultiplicityCoeff * (Real.log q + Real.log 5 + 1)) *
        DirichletLFunction.regularizedLowHeightMajorant y (1 / 2) +
      (4 * Real.sqrt y + 4 * Real.log 2) *
        (48 * DirichletLFunction.localMultiplicityCoeff *
          (Real.log q + Real.log (4 + ((H + 1 : ℕ) : ℝ)) + 1))) +
    DirichletLFunction.regularizedHighZeroTailMajorant q y H
      DirichletLFunction.localMultiplicityCoeff +
    DirichletLFunction.halfRemainderCoeff * (Real.log y + 1)

/-- If `m` excludes the exceptional conductors and a primitive nonprincipal
character of conductor at most the Page cutoff induces a character modulo `m`,
the truncated half-scale formula gives the stated explicit bound for `4 ≤ y ≤ X`.
The left strip and the high tail use the unconditional bounds. -/
public theorem larsen_half_log_of_page {X y : ℝ} {m : ℕ} (hX : 1 ≤ Real.log X) (hy : 4 ≤ y)
    (hyX : y ≤ X)
    (havoid :
      ∀
        e ∈
          DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight (larsenPageCutoff X)
            (larsenPageCutoff X) (1 - (1 / 65536 : ℝ) / Real.log (larsenPageCutoff X)),
        ¬e ∣ m)
    {q : Fin (larsenPageCutoff X)} (hq : 2 ≤ q.val + 1) (hd : q.val + 1 ∣ m)
    {χ : DirichletCharacter ℂ (q.val + 1)} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {H : ℕ} (hH : 2 ≤ H)
    (hHT : H + 1 ≤ larsenPageCutoff X) :
    ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤
      larsenHalfError X y (q.val + 1) H := by
  let S :=
    DirichletLFunction.completedZerosInRectangle χ hne
      (((1 / 2 : ℝ) : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I) ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I)
  have hT : 2 ≤ larsenPageCutoff X := hH.trans ((Nat.le_succ H).trans hHT)
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 4).trans hy
  have hy₂ : 2 ≤ y := (by norm_num only : (2 : ℝ) ≤ 4).trans hy
  have hB : 0 ≤ X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X)) :=
    mul_nonneg (zero_le_one.trans (hy₁.trans hyX)) (Real.exp_pos _).le
  have hright :=
    right_regularized_sum_le hq hp hne hy₂ hB S
      (fun ρ hρ ↦
        DirichletLFunction.rectangleZero_halfStrip_re_bounds hne (by norm_num only) (H + 1) hρ)
      (fun ρ hρ ↦
        larsen_bv_zero_power_le hX hy₁ hyX hT havoid hp hne hd
          (DirichletLFunction.mem_completedZerosInRectangle_iff.mp hρ).2
          ((DirichletLFunction.completedZerosInRectangle_height_le hne (1 / 2) (H + 1) hρ).trans
            (Nat.cast_le.mpr hHT)))
  have hf :=
    DirichletLFunction.logWeighted_half_truncated_left_log hq hp hne (fun h ↦ hne (inv_eq_one.mp h))
      hy H hH
  exact hf.trans (add_le_add (add_le_add (add_le_add hright le_rfl) le_rfl) le_rfl)

/-- For sufficiently large `X`, select a single prime before trimming the
two prime sets. The small-conductor half-scale error applies to every eligible
primitive nonprincipal character inducing a character modulo a retained slope
times a coprime sieve modulus. Take the truncation height to be the Page cutoff. -/
public theorem larsen_log_for_sieve_moduli :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      ∀ P S : Finset ℕ,
        (∀ p ∈ P, p.Prime) →
          (∀ p ∈ S, p.Prime) →
          ∃ j,
            j.Prime ∧
              ∀ Q ⊆ P,
                j ∉ Q →
                  ∀ d : ℕ,
                    d ∣ Q.prod id →
                      ∀ a : ℕ,
                        j.Coprime a →
                          ∀ q : Fin T,
                            2 ≤ q.val + 1 →
                              q.val + 1 ∣ (4 * (S.erase j).prod id * Q.prod id * d) * a →
                              ∀ χ : DirichletCharacter ℂ (q.val + 1),
                                χ.IsPrimitive →
                                  χ ≠ 1 →
                                  ∀ y : ℝ,
                                    4 ≤ y →
                                      y ≤ X →
                                      ‖Arithmetic.characterLogWeightedSum y χ -
                                            Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤
                                        larsenHalfError X y (q.val + 1) (T - 1) := by
  refine
    ((larsen_bv_exception_eventually.and (larsenPageCutoff_tendsto.eventually_ge_atTop 3)).and
          (Real.tendsto_log_atTop.eventually_ge_atTop 1)).mono
      ?_
  intro X ⟨⟨hsel, hT⟩, hX⟩ T P S hP hS
  obtain ⟨_, hsel'⟩ := hsel
  obtain ⟨j, hj, _, _, hav⟩ := hsel' P S hP hS
  refine ⟨j, hj, fun Q hQ hjQ d hd a ha q hq hdiv χ hp hn y hy hyX ↦ ?_⟩
  exact
    larsen_half_log_of_page hX hy hyX (hav Q hQ hjQ d hd a ha) hq hdiv hp hn
      (Nat.le_sub_of_add_le hT) (Nat.sub_add_cancel ((by decide : 1 ≤ 3).trans hT)).le

/-- At scales at least four, the left-strip majorant increases with the scale. -/
private theorem low_majorant_mono {y X : ℝ} (hy : 4 ≤ y) (hyX : y ≤ X) :
    DirichletLFunction.regularizedLowHeightMajorant y (1 / 2) ≤
      DirichletLFunction.regularizedLowHeightMajorant X (1 / 2) := by
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 4).trans hy
  have hlog := Real.log_le_log (zero_lt_one.trans_le hy₁) hyX
  have hlog₀ := Real.log_nonneg hy₁
  have hs := Real.sqrt_le_sqrt hyX
  unfold DirichletLFunction.regularizedLowHeightMajorant
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact
    add_le_add
      (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num only))
          (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _)
          (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)))
        (mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) (Real.log_nonneg (by norm_num only))))
      (mul_le_mul_of_nonneg_left hs
        (add_nonneg (by norm_num only)
          (mul_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only)))))

/-- The high-zero bound increases with the scale and log conductor when both
are nonnegative. Keep the truncation height fixed. -/
private theorem high_majorant_le {y X : ℝ} {q Q H : ℕ} (hyX : y ≤ X) (hX₀ : 0 ≤ X)
    (hlq : Real.log q ≤ Real.log Q) (hlq₀ : 0 ≤ Real.log q)
    (hK : 0 ≤ DirichletLFunction.localMultiplicityCoeff) (hl2 : 0 ≤ Real.log 2) :
    DirichletLFunction.regularizedHighZeroTailMajorant q y H
        DirichletLFunction.localMultiplicityCoeff ≤
      DirichletLFunction.regularizedHighZeroTailMajorant Q X H
        DirichletLFunction.localMultiplicityCoeff := by
  unfold DirichletLFunction.regularizedHighZeroTailMajorant
  have hlogH : 0 ≤ Real.log ((H + 3 : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 3).trans (Nat.le_add_left 3 H)))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact
      div_le_div_of_nonneg_right
        (mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyX (by norm_num only : (0 : ℝ) ≤ 24)) hK)
          hlq hlq₀ (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 24) hX₀) hK))
        (Nat.cast_nonneg _)
  · exact
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyX (by norm_num only : (0 : ℝ) ≤ 192)) hK)
          (add_nonneg hlogH (by norm_num only)))
        (add_nonneg (Nat.cast_nonneg _) (by norm_num only))
  · exact
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hlq) le_rfl) (by norm_num only))
        hl2

/-- Replace the scale and conductor in the half-scale error by their common
upper bounds. Each contribution is monotone in the corresponding variable,
with the Page parameter and truncation height fixed. -/
public theorem larsen_half_error_le_endpoint {y X : ℝ} {q Q H : ℕ} (hy : 4 ≤ y) (hyX : y ≤ X)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) : larsenHalfError X y q H ≤ larsenHalfError X X Q H := by
  have ⟨hC, hK, _, _⟩ := DirichletLFunction.logWeighted_half_truncated_at
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 4).trans hy
  have hy₀ := zero_le_one.trans hy₁
  have hX₀ := hy₀.trans hyX
  have hl := Real.log_le_log (zero_lt_one.trans_le hy₁) hyX
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hlq := Real.log_le_log (zero_lt_one.trans_le hq₁) (Nat.cast_le.mpr hqQ)
  have hlq₀ := Real.log_nonneg hq₁
  have hlQ₀ := hlq₀.trans hlq
  have hl2 := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
  have hB := mul_nonneg hX₀ (Real.exp_pos (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X))).le
  have hfirst :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl larsenGenusCoeff) hlq)
        (by norm_num only : (0 : ℝ) ≤ 2))
      (add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) hB)
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hl2))
  have hleft :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hlq (le_refl (Real.log 5))) (le_refl (1 : ℝ)))
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK.le))
      (low_majorant_mono hy hyX)
      (DirichletLFunction.regularizedLowHeightMajorant_nonneg
        ((by norm_num only : (2 : ℝ) ≤ 4).trans hy))
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK.le)
        (add_nonneg (add_nonneg hlQ₀ (Real.log_nonneg (by norm_num only))) zero_le_one))
  have hHlog : 0 ≤ Real.log (4 + ((H + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg
      ((by norm_num only : (1 : ℝ) ≤ 4).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hmid :=
    mul_le_mul
      (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyX) (by norm_num only : (0 : ℝ) ≤ 4))
        (le_refl (4 * Real.log 2)))
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hlq (le_refl (Real.log (4 + ((H + 1 : ℕ) : ℝ))))) (le_refl (1 : ℝ)))
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK.le))
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK.le)
        (add_nonneg (add_nonneg hlq₀ hHlog) zero_le_one))
      (add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hl2))
  have htail := high_majorant_le (H := H) hyX hX₀ hlq hlq₀ hK.le hl2
  unfold larsenHalfError
  exact
    add_le_add (add_le_add (add_le_add hfirst (add_le_add hleft hmid)) htail)
      (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hC.le)

/-- If a positive natural cutoff is at most `exp u`, then adding a
natural offset of size `a` increases the logarithmic bound by at most `a`. -/
private theorem log_floor_add_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : 0 < n)
    (hnu : (n : ℝ) ≤ Real.exp u) (a : ℕ) : Real.log ((n : ℝ) + a) ≤ u + a := by
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have h₁ : (n : ℝ) + a ≤ (1 + (a : ℝ)) * Real.exp u := by
    rw [add_mul, one_mul]
    refine add_le_add hnu ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) a)
  have h₂ : 0 < 1 + (a : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  have hlog :=
    Real.log_le_log (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) (Nat.cast_nonneg _)) h₁
  rw [Real.log_mul h₂.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith only [hlog, Real.log_le_sub_one_of_pos h₂]

/-- For `u ≥ 5`, subtracting two after taking the natural floor of
`exp u` leaves at least half of `exp u`. This controls the tail denominator. -/
private theorem floor_sub_two_ge_half_exp {u : ℝ} (hu : 5 ≤ u) :
    Real.exp u / 2 ≤ ((⌊Real.exp u⌋₊ - 2 : ℕ) : ℝ) := by
  have he : 6 ≤ Real.exp u := by linarith only [hu, Real.add_one_le_exp u]
  have ht : 6 ≤ ⌊Real.exp u⌋₊ := (Nat.le_floor_iff (Real.exp_pos u).le).mpr (by exact_mod_cast he)
  rw [Nat.cast_sub ((by decide : 2 ≤ 6).trans ht), Nat.cast_ofNat]
  linarith only [he, Nat.lt_floor_add_one (Real.exp u)]

/-- The square-root scale at `exp (u^2)` lies below the Landau–Page power
bound for `u ≥ 5`, by comparison of exponential arguments. -/
private theorem sqrt_exp_sq_le {u : ℝ} (hu : 5 ≤ u) :
    Real.sqrt (Real.exp (u ^ 2)) ≤ Real.exp (u ^ 2) * Real.exp (-(1 / 65536 : ℝ) * u) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hu, sq_nonneg (u - 5)]

/-- The Landau–Page power bound for `exp (u^2)` is at least one when `u ≥ 5`. -/
private theorem weak_saving_ge_one {u : ℝ} (hu : 5 ≤ u) :
    1 ≤ Real.exp (u ^ 2) * Real.exp (-(1 / 65536 : ℝ) * u) := by
  rw [← Real.exp_add, Real.one_le_exp_iff]
  nlinarith only [hu, sq_nonneg (u - 5)]

/-- A single positive constant dominating the local count, arithmetic
remainder and shifted zero mass coefficients of the half-scale formula. -/
private noncomputable def larsenErrorCoeff : ℝ :=
  1 + DirichletLFunction.localMultiplicityCoeff + DirichletLFunction.halfRemainderCoeff +
    larsenGenusCoeff

/-- The fixed terms in the shifted zero mass coefficient are nonnegative. -/
private theorem genusCoeff_nonneg : 0 ≤ larsenGenusCoeff := by
  unfold larsenGenusCoeff
  exact
    add_nonneg (by norm_num only)
      (mul_nonneg
        (add_nonneg DirichletLFunction.LogFreeDensity.genusMassShift_pos.le
          DirichletLFunction.LogFreeDensity.genusMassCenter_pos.le)
        (add_nonneg (Real.log_nonneg (by norm_num only)) zero_le_one))

/-- Bound the three terms in the left-strip majorant by one quadratic
logarithmic polynomial times an upper bound for the square-root scale. -/
private theorem half_low_majorant_le {X B W : ℝ} (hB : 1 ≤ B) (hW : 1 ≤ W) (hl₀ : 0 ≤ Real.log X)
    (hl : Real.log X + 1 ≤ W) (hS : Real.sqrt X ≤ B) :
    DirichletLFunction.regularizedLowHeightMajorant X (1 / 2) ≤ 16 * (B * W ^ 2) := by
  have hl2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have hW₂ : W ≤ W ^ 2 := by nlinarith only [hW, sq_nonneg (W - 1)]
  have hlogSq := pow_le_pow_left₀ hl₀ (by linarith only [hl] : Real.log X ≤ W) 2
  have hm₁ := mul_le_mul hS hlogSq (sq_nonneg _) (zero_le_one.trans hB)
  have hm₂ := mul_le_mul hl2 hl (add_nonneg hl₀ zero_le_one) zero_le_one
  have hm₃ := mul_le_mul_of_nonneg_left hW₂ (zero_le_one.trans hB)
  have hm₄ := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hW)
  have hm₆ :=
    mul_le_mul (by linarith only [hl2] : 8 + 4 * Real.log 2 ≤ 12) hS (Real.sqrt_nonneg _)
      (by norm_num only)
  have hm₇ := mul_le_mul_of_nonneg_left (one_le_pow₀ hW (n := 2)) (zero_le_one.trans hB)
  rw [mul_one] at hm₇
  have hs₂ := (hm₂.trans hm₄).trans hm₃
  have hs₃ := hm₆.trans (mul_le_mul_of_nonneg_left hm₇ (by norm_num only : (0 : ℝ) ≤ 12))
  rw [DirichletLFunction.regularizedLowHeightMajorant, ← Real.sqrt_eq_rpow, mul_assoc 2]
  calc
    _ ≤ 15 * (B * W ^ 2) :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm₁ (by norm_num only)) hs₂) hs₃).trans_eq
        (by ring)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (by norm_num only)
        (mul_nonneg (zero_le_one.trans hB) (sq_nonneg W))

/-- With height given by the natural floor of `exp u`, the high-zero
tail at distribution scale `exp (u^2)` has one logarithmic factor.
The two tail denominators are at least half of `exp u`. -/
private theorem half_tail_error_le {X u B W : ℝ} {T : ℕ} (hu : 5 ≤ u) (hT : T = ⌊Real.exp u⌋₊)
    (hX : X = Real.exp (u ^ 2)) (hB : B = X * Real.exp (-(1 / 65536 : ℝ) * u)) (hB₁ : 1 ≤ B)
    (hW : W = 1 + u ^ 2) :
    DirichletLFunction.regularizedHighZeroTailMajorant T X (T - 1)
        DirichletLFunction.localMultiplicityCoeff ≤
      1616 * (larsenErrorCoeff * B * W) := by
  let K := DirichletLFunction.localMultiplicityCoeff
  let A := larsenErrorCoeff
  have ⟨hC, hK, _, _⟩ := DirichletLFunction.logWeighted_half_truncated_at
  have hKA : K ≤ A := by
    change DirichletLFunction.localMultiplicityCoeff ≤ larsenErrorCoeff
    unfold larsenErrorCoeff
    linarith only [hC, genusCoeff_nonneg]
  have hGA : larsenGenusCoeff ≤ A := by
    unfold A larsenErrorCoeff
    linarith only [hK, hC]
  have hA₁ : 1 ≤ A := by
    unfold A larsenErrorCoeff
    linarith only [hK, hC, genusCoeff_nonneg]
  have hW₁ : 1 ≤ W := by
    rw [hW]; linarith only [sq_nonneg u]
  have huL : u ≤ u ^ 2 := by nlinarith only [hu, sq_nonneg (u - 5)]
  have he : 6 ≤ Real.exp u := by linarith only [hu, Real.add_one_le_exp u]
  have hT₆ : 6 ≤ T := by
    rw [hT]
    exact (Nat.le_floor_iff (Real.exp_pos u).le).mpr (by exact_mod_cast he)
  have hT₀ : 0 < T := (by decide : 0 < 6).trans_le hT₆
  have hTu : (T : ℝ) ≤ Real.exp u := hT ▸ Nat.floor_le (Real.exp_pos _).le
  have hlogT : Real.log T ≤ u := by
    simpa only [Nat.cast_zero, add_zero] using
      log_floor_add_le ((by norm_num only : (0 : ℝ) ≤ 5).trans hu) T hT₀ hTu 0
  have hH : T - 1 + 3 = T + 2 := by omega
  have hden : Real.exp u / 2 ≤ ((T - 1 - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, hT]
    exact floor_sub_two_ge_half_exp hu
  have hratio : X ≤ 2 * B * ((T - 1 - 1 : ℕ) : ℝ) := by
    have hprod := mul_le_mul_of_nonneg_left hden (zero_le_one.trans hB₁)
    have hx' : X ≤ B * Real.exp u := by
      rw [hB, mul_assoc, ← Real.exp_add]
      exact
        le_mul_of_one_le_right (hX ▸ (Real.exp_pos _).le)
          (Real.one_le_exp_iff.mpr (by linarith only [hu]))
    linarith only [hprod, hx']
  have hp : 0 < ((T - 1 - 1 : ℕ) : ℝ) := (div_pos (Real.exp_pos _) (by norm_num only)).trans_le hden
  have huDiv : X / ((T - 1 - 1 : ℕ) : ℝ) ≤ 2 * B := (div_le_iff₀ hp).mpr hratio
  have hden' : ((T - 1 - 1 : ℕ) : ℝ) ≤ (T - 1 : ℕ) + 3 := by
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_add_of_nonneg_right (by norm_num only))
  have hX₀ : 0 ≤ X := hX ▸ (Real.exp_pos _).le
  have hvDiv := (div_le_div_of_nonneg_left hX₀ hp hden').trans huDiv
  have hlogH : Real.log ((T - 1 + 3 : ℕ) : ℝ) + 2 ≤ 4 * W := by
    rw [hH, Nat.cast_add, Nat.cast_ofNat]
    have hlog : Real.log ((T : ℝ) + 2) ≤ u + 2 := by
      simpa only [Nat.cast_ofNat] using
        log_floor_add_le ((by norm_num only : (0 : ℝ) ≤ 5).trans hu) T hT₀ hTu 2
    rw [hW]
    linarith only [hlog, huL, sq_nonneg u]
  have hlogW : Real.log T ≤ W := by
    rw [hW]; linarith only [hlogT, huL]
  have hW₀ := zero_le_one.trans hW₁
  have hB₀ := zero_le_one.trans hB₁
  have hA₀ := zero_le_one.trans hA₁
  have h₁ : 24 * X * K * Real.log T / ((T - 1 - 1 : ℕ) : ℝ) ≤ 48 * (A * B * W) := by
    have h :=
      mul_le_mul (mul_le_mul_of_nonneg_left huDiv (by norm_num only : (0 : ℝ) ≤ 24))
        (mul_le_mul hKA hlogW (Real.log_natCast_nonneg T) hA₀)
        (mul_nonneg hK.le (Real.log_natCast_nonneg T))
        (mul_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hB₀))
    convert h using 1 <;> ring
  have h₂ :
    192 * X * K * (Real.log ((T - 1 + 3 : ℕ) : ℝ) + 2) / ((T - 1 : ℕ) + (3 : ℝ)) ≤
      1536 * (A * B * W) := by
    have hh₀ : 0 ≤ Real.log ((T - 1 + 3 : ℕ) : ℝ) + 2 :=
      add_nonneg (Real.log_natCast_nonneg _) (by norm_num only)
    have h :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvDiv (by norm_num only : (0 : ℝ) ≤ 192))
        (mul_le_mul hKA hlogH hh₀ hA₀) (mul_nonneg hK.le hh₀)
        (mul_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hB₀))
    convert h using 1 <;> ring
  have hs : larsenGenusCoeff + Real.log T ≤ A * W := by
    rw [hW]
    have hh := mul_le_mul_of_nonneg_right hA₁ (sq_nonneg u)
    nlinarith only [hh, hGA, hlogT, huL]
  have hAW := mul_le_mul_of_nonneg_right hB₁ (mul_nonneg hA₀ hW₀)
  have hAW' : A * W ≤ A * B * W := by nlinarith only [hAW]
  have hl2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have h₃ : Real.log 2 * (32 * (larsenGenusCoeff + Real.log T)) ≤ 32 * (A * B * W) := by
    have hh₀ := add_nonneg genusCoeff_nonneg (Real.log_natCast_nonneg T)
    exact
      (mul_le_mul_of_nonneg_right hl2 (mul_nonneg (by norm_num only) hh₀)).trans
        (by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hs.trans hAW') (by norm_num only))
  unfold DirichletLFunction.regularizedHighZeroTailMajorant
  have hc :
    12 + DirichletLFunction.LogFreeDensity.genusMassShift * (Real.log 4 + 1) + Real.log T +
        DirichletLFunction.LogFreeDensity.genusMassCenter * (Real.log 4 + 1) =
      larsenGenusCoeff + Real.log T := by
    unfold larsenGenusCoeff; ring
  rw [hc]
  linarith only [h₁, h₂, h₃, mul_nonneg (mul_nonneg hA₀ hB₀) hW₀]

/-- Bound the full half-scale error at distribution scale `exp (u^2)`
by the Page power saving times a cubic polynomial in the logarithm.
The left strip determines the degree of the polynomial. -/
private theorem half_main_error_le {X u B W : ℝ} {T : ℕ} (hu : 5 ≤ u) (hT : T = ⌊Real.exp u⌋₊)
    (hX : X = Real.exp (u ^ 2)) (hB : B = X * Real.exp (-(1 / 65536 : ℝ) * u))
    (hW : W = 1 + u ^ 2) :
    larsenHalfError X X T (T - 1) ≤ 4096 * (larsenErrorCoeff * B * W ^ 3) := by
  let K := DirichletLFunction.localMultiplicityCoeff
  let C := DirichletLFunction.halfRemainderCoeff
  let A := larsenErrorCoeff
  have ⟨hC, hK, _, _⟩ := DirichletLFunction.logWeighted_half_truncated_at
  have hKA : K ≤ A := by
    unfold K A larsenErrorCoeff; linarith only [hC, genusCoeff_nonneg]
  have hCA : C ≤ A := by
    unfold C A larsenErrorCoeff; linarith only [hK, genusCoeff_nonneg]
  have hGA : larsenGenusCoeff ≤ A := by
    unfold A larsenErrorCoeff; linarith only [hK, hC]
  have hA₁ : 1 ≤ A := by
    unfold A larsenErrorCoeff; linarith only [hK, hC, genusCoeff_nonneg]
  have hA₀ := zero_le_one.trans hA₁
  have hL : Real.log X = u ^ 2 := by rw [hX, Real.log_exp]
  have hW₁ : 1 ≤ W := by
    rw [hW]; linarith only [sq_nonneg u]
  have hW₀ := zero_le_one.trans hW₁
  have hB₁ : 1 ≤ B := by
    rw [hB, hX]; exact weak_saving_ge_one hu
  have hB₀ := zero_le_one.trans hB₁
  have hS : Real.sqrt X ≤ B := by
    rw [hB, hX]; exact sqrt_exp_sq_le hu
  have hu₀ : 0 ≤ u := (by norm_num only : (0 : ℝ) ≤ 5).trans hu
  have huL : u ≤ u ^ 2 := by nlinarith only [hu, sq_nonneg (u - 5)]
  have he : 6 ≤ Real.exp u := by linarith only [hu, Real.add_one_le_exp u]
  have hT₆ : 6 ≤ T := by
    rw [hT]
    exact (Nat.le_floor_iff (Real.exp_pos u).le).mpr (by exact_mod_cast he)
  have hT₀ : 0 < T := (by decide : 0 < 6).trans_le hT₆
  have hTu : (T : ℝ) ≤ Real.exp u := hT ▸ Nat.floor_le (Real.exp_pos _).le
  have hTlog : Real.log T ≤ u := by
    simpa only [Nat.cast_zero, add_zero] using log_floor_add_le hu₀ T hT₀ hTu 0
  have hTlog₀ := Real.log_natCast_nonneg T
  have hl2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have hl5 : Real.log 5 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 5)]
  have hTlog4 : Real.log (4 + ((T - 1 + 1 : ℕ) : ℝ)) ≤ u + 4 := by
    rw [Nat.sub_add_cancel ((by decide : 1 ≤ 6).trans hT₆), add_comm]
    simpa only [Nat.cast_ofNat] using log_floor_add_le hu₀ T hT₀ hTu 4
  have hGW : larsenGenusCoeff + Real.log T ≤ A * W := by
    rw [hW]
    nlinarith only [hGA, hTlog, huL, mul_le_mul_of_nonneg_right hA₁ (sq_nonneg u)]
  have hb : 8 * B + 4 * Real.log 2 ≤ 12 * B := by linarith only [hB₁, hl2]
  have hr :
    (8 * B + 4 * Real.log 2) * (2 * (larsenGenusCoeff + Real.log T)) ≤ 24 * (A * B * W) := by
    have h :=
      mul_le_mul hb (mul_le_mul_of_nonneg_left hGW (by norm_num only : (0 : ℝ) ≤ 2))
        (mul_nonneg (by norm_num only) (add_nonneg genusCoeff_nonneg hTlog₀))
        (mul_nonneg (by norm_num only) hB₀)
    linarith only [h]
  have hleft :
    (3 * K * (Real.log T + Real.log 5 + 1)) *
        DirichletLFunction.regularizedLowHeightMajorant X (1 / 2) ≤
      240 * (A * B * W ^ 3) := by
    have hw : Real.log T + Real.log 5 + 1 ≤ 5 * W := by
      rw [hW]
      linarith only [hTlog, hl5, huL, sq_nonneg u]
    have hs :=
      half_low_majorant_le hB₁ hW₁
        (by
          rw [hL]; exact sq_nonneg u)
        (by rw [hL, hW, add_comm]) hS
    have hx₂ : 2 ≤ X := by
      rw [hX]; nlinarith only [hu, Real.add_one_le_exp (u ^ 2)]
    have h :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hKA (by norm_num only : (0 : ℝ) ≤ 3)) hw
          (add_nonneg (add_nonneg hTlog₀ (Real.log_nonneg (by norm_num only))) zero_le_one)
          (mul_nonneg (by norm_num only) hA₀))
        hs (DirichletLFunction.regularizedLowHeightMajorant_nonneg hx₂)
        (mul_nonneg (mul_nonneg (by norm_num only) hA₀) (mul_nonneg (by norm_num only) hW₀))
    linarith only [h]
  have hmid :
    (4 * Real.sqrt X + 4 * Real.log 2) *
        (48 * K * (Real.log T + Real.log (4 + ((T - 1 + 1 : ℕ) : ℝ)) + 1)) ≤
      1920 * (A * B * W) := by
    have hw : Real.log T + Real.log (4 + ((T - 1 + 1 : ℕ) : ℝ)) + 1 ≤ 5 * W := by
      rw [hW]
      linarith only [hTlog, hTlog4, huL, sq_nonneg u]
    have hw₀ : 0 ≤ Real.log T + Real.log (4 + ((T - 1 + 1 : ℕ) : ℝ)) + 1 :=
      add_nonneg
        (add_nonneg hTlog₀
          (Real.log_nonneg
            ((by norm_num only : (1 : ℝ) ≤ 4).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))))
        zero_le_one
    have hbmid : 4 * Real.sqrt X + 4 * Real.log 2 ≤ 8 * B := by linarith only [hS, hl2, hB₁]
    have h :=
      mul_le_mul hbmid
        (mul_le_mul (mul_le_mul_of_nonneg_left hKA (by norm_num only : (0 : ℝ) ≤ 48)) hw hw₀
          (mul_nonneg (by norm_num only) hA₀))
        (mul_nonneg (mul_nonneg (by norm_num only) hK.le) hw₀) (mul_nonneg (by norm_num only) hB₀)
    linarith only [h]
  have ht := half_tail_error_le hu hT hX hB hB₁ hW
  have hrem : C * (Real.log X + 1) ≤ A * B * W := by
    have hAB : C ≤ A * B := hCA.trans (le_mul_of_one_le_right hA₀ hB₁)
    have hl₀ : 0 ≤ Real.log X + 1 := by
      rw [hL]; exact add_nonneg (sq_nonneg _) zero_le_one
    exact mul_le_mul hAB (by rw [hL, hW, add_comm]) hl₀ (mul_nonneg hA₀ hB₀)
  have hW₃ : W ≤ W ^ 3 := by
    rw [pow_succ, mul_comm]
    exact le_mul_of_one_le_right hW₀ (one_le_pow₀ hW₁)
  have hBW := mul_le_mul_of_nonneg_left hW₃ (mul_nonneg hA₀ hB₀)
  have hpos := mul_nonneg (mul_nonneg hA₀ hB₀) (pow_nonneg hW₀ 3)
  have hsqrtLog : Real.sqrt (Real.log X) = u := by rw [hL, Real.sqrt_sq hu₀]
  unfold larsenHalfError
  rw [hsqrtLog, ← hB]
  change _ ≤ 4096 * (A * B * W ^ 3)
  linarith only [hr, hleft, hmid, ht, hrem, hBW, hpos]

/-- At sufficiently large distribution endpoint `X), the half-scale
error with conductor and height given by the Page cutoff is bounded by
`X exp(-sqrt(log X)/65536)` times a cubic logarithmic polynomial. -/
public theorem larsen_half_error_polynomial :
    ∃ K : ℝ,
      0 < K ∧
        ∀ᶠ X : ℝ in Filter.atTop,
          let T := larsenPageCutoff X
          larsenHalfError X X T (T - 1) ≤
            K * (1 + Real.log X) ^ 3 *
              (X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X))) := by
  refine ⟨4096 * larsenErrorCoeff, ?_, ?_⟩
  · have ⟨hC, hK, _, _⟩ := DirichletLFunction.logWeighted_half_truncated_at
    unfold larsenErrorCoeff
    linarith only [hC, hK, genusCoeff_nonneg]
  refine
    ((Real.tendsto_log_atTop.eventually_ge_atTop 25).and (Filter.eventually_ge_atTop (1 : ℝ))).mono
      ?_
  intro X ⟨hlog, hx⟩
  let u := Real.sqrt (Real.log X)
  have hu : 5 ≤ u := by
    dsimp only [u]
    rw [← Real.sqrt_sq (by norm_num only : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num only] using hlog)
  have hL : u ^ 2 = Real.log X := Real.sq_sqrt ((by norm_num only : (0 : ℝ) ≤ 25).trans hlog)
  have hX : X = Real.exp (u ^ 2) := by rw [hL, Real.exp_log (zero_lt_one.trans_le hx)]
  have hb :=
    half_main_error_le hu (T := larsenPageCutoff X) rfl hX rfl
      (show 1 + Real.log X = 1 + u ^ 2 by rw [hL])
  exact hb.trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.AGP
