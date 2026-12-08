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
  exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg _))
    (add_le_add hsq le_rfl)

/-- Bound the quadratic ordinate weight of a finite right-strip packet of
a primitive nonprincipal character by its unconditional shifted zero mass.
The divisor multiplicities are nonnegative, so the full shifted sum bounds the packet. -/
private theorem right_ordinate_mass_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (S : Finset ℂ)
    (hre : ∀ ρ ∈ S, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1) :
    (∑ ρ ∈ S, (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) /
        (1 + ρ.im ^ 2)) ≤
      2 * (12 + DirichletLFunction.LogFreeDensity.genusMassShift * (Real.log 4 + 1) +
        Real.log q + DirichletLFunction.LogFreeDensity.genusMassCenter * (Real.log 4 + 1)) := by
  have hinv : χ⁻¹ ≠ 1 := fun h ↦ hne (inv_eq_one.mp h)
  have hs := DirichletLFunction.LogFreeDensity.summable_genusInvSq hq hne hp hinv
    (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num only [Complex.ofReal_re])
  have hpos (ρ : ℂ) : 0 ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    rw [DirichletLFunction.completed_divisor_eq_orderNat hne, Int.cast_natCast]
    exact Nat.cast_nonneg _
  refine ((Finset.sum_le_sum fun ρ hρ ↦ ?_).trans
    (hs.sum_le_tsum S (fun ρ _ ↦ mul_nonneg (hpos ρ) (sq_nonneg _)))).trans
      (DirichletLFunction.completed_genusMass_3_2_bound hq hp hne hinv)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (ordinate_weight_le_shift ρ (hre ρ hρ).1 (hre ρ hρ).2) (hpos ρ)

/-- The conductor-independent part of the genus mass bound at three halves,
used in the regularized right-strip budget. -/
private noncomputable def larsenGenusCoeff : ℝ :=
  12 + (DirichletLFunction.LogFreeDensity.genusMassShift +
    DirichletLFunction.LogFreeDensity.genusMassCenter) * (Real.log 4 + 1)

/-- For a right-strip packet whose scale powers are at most `B`, bound its
regularized half-scale contribution using the shifted zero mass. -/
private theorem right_regularized_sum_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {y B : ℝ}
    (hy : 2 ≤ y) (hB : 0 ≤ B) (S : Finset ℂ) (hre : ∀ ρ ∈ S, 1 / 2 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hpow : ∀ ρ ∈ S, y ^ ρ.re ≤ B) :
    (∑ ρ ∈ S, ‖DirichletLFunction.regularizedLogHalfZeroTerm χ y ρ‖) ≤
      (8 * B + 4 * Real.log 2) * (2 * (larsenGenusCoeff + Real.log q)) := by
  let M (ρ : ℂ) := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  have hmass := right_ordinate_mass_le hq hp hne S hre
  have hmass' : (∑ ρ ∈ S, M ρ / (1 + ρ.im ^ 2)) ≤
      2 * (larsenGenusCoeff + Real.log q) := by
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
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (add_le_add hpow' le_rfl) hM) (add_nonneg zero_le_one (sq_nonneg _))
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
public theorem larsen_half_log_of_page {X y : ℝ} {m : ℕ} (hX : 1 ≤ Real.log X)
    (hy : 4 ≤ y) (hyX : y ≤ X)
    (havoid : ∀ e ∈ DirichletLFunction.LogFreeDensity.exceptionalConductorsAtHeight
        (larsenPageCutoff X) (larsenPageCutoff X)
        (1 - (1 / 65536 : ℝ) / Real.log (larsenPageCutoff X)), ¬e ∣ m)
    {q : Fin (larsenPageCutoff X)} (hq : 2 ≤ q.val + 1) (hd : q.val + 1 ∣ m)
    {χ : DirichletCharacter ℂ (q.val + 1)} (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {H : ℕ} (hH : 2 ≤ H) (hHT : H + 1 ≤ larsenPageCutoff X) :
    ‖Arithmetic.characterLogWeightedSum y χ - Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤
      larsenHalfError X y (q.val + 1) H := by
  let S := DirichletLFunction.completedZerosInRectangle χ hne
    (((1 / 2 : ℝ) : ℂ) - ((H + 1 : ℕ) : ℝ) * Complex.I)
    ((1 : ℂ) + ((H + 1 : ℕ) : ℝ) * Complex.I)
  have hT : 2 ≤ larsenPageCutoff X := hH.trans ((Nat.le_succ H).trans hHT)
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 4).trans hy
  have hy₂ : 2 ≤ y := (by norm_num only : (2 : ℝ) ≤ 4).trans hy
  have hB : 0 ≤ X * Real.exp (-(1 / 65536 : ℝ) * Real.sqrt (Real.log X)) :=
    mul_nonneg (zero_le_one.trans (hy₁.trans hyX)) (Real.exp_pos _).le
  have hright := right_regularized_sum_le hq hp hne hy₂ hB S
    (fun ρ hρ ↦ DirichletLFunction.rectangleZero_halfStrip_re_bounds hne
      (by norm_num only) (H + 1) hρ)
    (fun ρ hρ ↦ larsen_bv_zero_power_le hX hy₁ hyX hT havoid hp hne hd
      (DirichletLFunction.mem_completedZerosInRectangle_iff.mp hρ).2
      ((DirichletLFunction.completedZerosInRectangle_height_le hne (1 / 2) (H + 1) hρ).trans
        (Nat.cast_le.mpr hHT)))
  have hf := DirichletLFunction.logWeighted_half_truncated_left_log hq hp hne
    (fun h ↦ hne (inv_eq_one.mp h)) hy H hH
  exact hf.trans (add_le_add (add_le_add (add_le_add hright le_rfl) le_rfl) le_rfl)

/-- For sufficiently large `X`, select a single prime before trimming the
two prime sets. The small-conductor half-scale error applies to every eligible
primitive nonprincipal character inducing a character modulo a retained slope
times a coprime sieve modulus. Take the truncation height to be the Page cutoff. -/
public theorem larsen_log_for_sieve_moduli :
    ∀ᶠ X : ℝ in Filter.atTop,
      let T := larsenPageCutoff X
      ∀ P S : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ S, p.Prime) →
      ∃ j, j.Prime ∧
        ∀ Q ⊆ P, j ∉ Q → ∀ d : ℕ, d ∣ Q.prod id → ∀ a : ℕ, j.Coprime a →
        ∀ q : Fin T, 2 ≤ q.val + 1 →
          q.val + 1 ∣ (4 * (S.erase j).prod id * Q.prod id * d) * a →
            ∀ χ : DirichletCharacter ℂ (q.val + 1), χ.IsPrimitive → χ ≠ 1 →
              ∀ y : ℝ, 4 ≤ y → y ≤ X →
                ‖Arithmetic.characterLogWeightedSum y χ -
                    Arithmetic.characterLogWeightedSum (y / 2) χ‖ ≤
                  larsenHalfError X y (q.val + 1) (T - 1) := by
  refine ((larsen_bv_exception_eventually.and (larsenPageCutoff_tendsto.eventually_ge_atTop 3)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)).mono ?_
  intro X ⟨⟨hsel, hT⟩, hX⟩ T P S hP hS
  obtain ⟨_, hsel'⟩ := hsel
  obtain ⟨j, hj, _, _, hav⟩ := hsel' P S hP hS
  refine ⟨j, hj, fun Q hQ hjQ d hd a ha q hq hdiv χ hp hn y hy hyX ↦ ?_⟩
  exact larsen_half_log_of_page hX hy hyX (hav Q hQ hjQ d hd a ha) hq hdiv hp hn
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
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num only))
      (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _)
      (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) (Real.log_nonneg (by norm_num only))))
    (mul_le_mul_of_nonneg_left hs
      (add_nonneg (by norm_num only) (mul_nonneg (by norm_num only)
        (Real.log_nonneg (by norm_num only)))))

/-- The high-zero bound increases with the scale and log conductor when both
are nonnegative. Keep the truncation height fixed. -/
private theorem high_majorant_le {y X : ℝ} {q Q H : ℕ} (hyX : y ≤ X)
    (hX₀ : 0 ≤ X) (hlq : Real.log q ≤ Real.log Q) (hlq₀ : 0 ≤ Real.log q)
    (hK : 0 ≤ DirichletLFunction.localMultiplicityCoeff) (hl2 : 0 ≤ Real.log 2) :
    DirichletLFunction.regularizedHighZeroTailMajorant q y H
        DirichletLFunction.localMultiplicityCoeff ≤
      DirichletLFunction.regularizedHighZeroTailMajorant Q X H
        DirichletLFunction.localMultiplicityCoeff := by
  unfold DirichletLFunction.regularizedHighZeroTailMajorant
  have hlogH : 0 ≤ Real.log ((H + 3 : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr
      ((by decide : 1 ≤ 3).trans (Nat.le_add_left 3 H)))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyX
        (by norm_num only : (0 : ℝ) ≤ 24)) hK) hlq hlq₀
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 24) hX₀) hK))
      (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hyX (by norm_num only : (0 : ℝ) ≤ 192)) hK)
        (add_nonneg hlogH (by norm_num only))) (add_nonneg (Nat.cast_nonneg _) (by norm_num only))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hlq) le_rfl) (by norm_num only)) hl2

/-- Replace the scale and conductor in the half-scale error by their common
upper bounds. Each contribution is monotone in the corresponding variable,
with the Page parameter and truncation height fixed. -/
public theorem larsen_half_error_le_endpoint {y X : ℝ} {q Q H : ℕ}
    (hy : 4 ≤ y) (hyX : y ≤ X) (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    larsenHalfError X y q H ≤ larsenHalfError X X Q H := by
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
  have hfirst := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl larsenGenusCoeff) hlq)
      (by norm_num only : (0 : ℝ) ≤ 2))
    (add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 8) hB)
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hl2))
  have hleft := mul_le_mul
    (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hlq (le_refl (Real.log 5))) (le_refl (1 : ℝ)))
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK.le))
    (low_majorant_mono hy hyX)
    (DirichletLFunction.regularizedLowHeightMajorant_nonneg
      ((by norm_num only : (2 : ℝ) ≤ 4).trans hy))
    (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hK.le)
      (add_nonneg (add_nonneg hlQ₀ (Real.log_nonneg (by norm_num only))) zero_le_one))
  have hHlog : 0 ≤ Real.log (4 + ((H + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg ((by norm_num only : (1 : ℝ) ≤ 4).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hmid := mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyX)
      (by norm_num only : (0 : ℝ) ≤ 4)) (le_refl (4 * Real.log 2)))
    (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add hlq (le_refl (Real.log (4 + ((H + 1 : ℕ) : ℝ))))) (le_refl (1 : ℝ)))
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK.le))
    (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 48) hK.le)
      (add_nonneg (add_nonneg hlq₀ hHlog) zero_le_one))
    (add_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hl2))
  have htail := high_majorant_le (H := H) hyX hX₀ hlq hlq₀ hK.le hl2
  unfold larsenHalfError
  exact add_le_add (add_le_add (add_le_add hfirst (add_le_add hleft hmid)) htail)
    (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hC.le)

end PseudoPrime.AnalyticNumberTheory.AGP
