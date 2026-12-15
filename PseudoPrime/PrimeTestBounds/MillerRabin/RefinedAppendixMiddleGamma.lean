/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pole and Gamma cancellation at a cutoff inside the Appendix A support -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Removing the singular factor gives a quarter of an exponential
majorant, using all four terms of the geometric denominator. -/
private theorem appendix_gamma_kernel_quarter {y : ℝ} (hy : 0 < y) :
    splineGammaRemainderKernel y * (Real.exp (y / 2) - 1) ≤ Real.exp (-y) / 4 := by
  let x := Real.exp (-y / 2)
  have hx₀ : 0 < x := Real.exp_pos _
  have hx₁ : x < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hy])
  have hpow (n : ℕ) : x ^ n = Real.exp ((n : ℝ) * (-y / 2)) :=
    (Real.exp_natCast_mul n (-y / 2)).symm
  have hx₅ : Real.exp (-(5 / 2) * y) = x ^ 5 := by
    rw [hpow]
    congr 1
    push_cast
    ring
  have hx₄ : Real.exp (-2 * y) = x ^ 4 := by
    rw [hpow]
    congr 1
    push_cast
    ring
  have hx₂ : Real.exp (-y) = x ^ 2 := by
    rw [hpow]
    congr 1
    push_cast
    ring
  have hinv : Real.exp (y / 2) = x⁻¹ := by rw [← Real.exp_neg, neg_div, neg_neg]
  have hd : 0 < 1 - x ^ 4 := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by norm_num only))
  rw [splineGammaRemainderKernel, hx₅, hx₄, hinv, hx₂, div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hx' : x ^ 5 * (x⁻¹ - 1) = x ^ 4 * (1 - x) := by
    rw [pow_succ x 4, mul_assoc, mul_sub, mul_inv_cancel₀ hx₀.ne', mul_one]
  rw [hx']
  have hgeom : 4 * x ^ 2 ≤ 1 + x + x ^ 2 + x ^ 3 := by
    have h₁ := mul_nonneg hx₀.le (sub_nonneg.mpr hx₁.le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁.le)
        (show 0 ≤ 1 + 2 * x - x ^ 2 by linarith only [h₁, hx₀])]
  have hm := mul_le_mul_of_nonneg_right hgeom (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁.le))
  linarith only [hm]

/-- A weighted difference bound with constant `K` bounds the absolute
Gamma remainder by `K / 2` times the decay at the cutoff. -/
private theorem appendix_gamma_integral_half {G : ℝ → ℝ} {K S : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ y > 0, |G S - G (S - y)| ≤ 2 * K * Real.exp (-S / 2) * (Real.exp (y / 2) - 1)) :
    |∫ y in Set.Ioi (0 : ℝ), splineGammaRemainderKernel y * (G S - G (S - y))| ≤
      K / 2 * Real.exp (-S / 2) := by
  let a := 2 * K * Real.exp (-S / 2)
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg zero_le_two hK) (Real.exp_nonneg _)
  have hdom :
    ∀ᵐ y ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      ‖splineGammaRemainderKernel y * (G S - G (S - y))‖ ≤ (a / 4) * Real.exp (-y) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
      have hk := (spline_gamma_kernel_mul_le hy).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
      calc
        _ ≤ splineGammaRemainderKernel y * (a * (Real.exp (y / 2) - 1)) :=
          mul_le_mul_of_nonneg_left (hdiff y hy) hk
        _ = a * (splineGammaRemainderKernel y * (Real.exp (y / 2) - 1)) := by ring
        _ ≤ a * (Real.exp (-y) / 4) :=
          mul_le_mul_of_nonneg_left (appendix_gamma_kernel_quarter hy) ha
        _ = _ := by ring
  have hb :=
    MeasureTheory.norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul (a / 4)) hdom
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hb
  exact
    hb.trans_eq
      (by
        dsimp only [a]; ring)

/-- The omitted positive pole tail is bounded by the weighted remainder
height times the exponential decay at the cutoff. -/
private theorem appendix_pole_tail_le {M S : ℝ}
    (hsize : ∀ u ≥ S, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2)) :
    |Real.exp (S / 2) * ∫ u in Set.Ioi S, Real.exp (-u / 2) * refinedAppendixRemainder u| ≤
      M * Real.exp (-S / 2) := by
  have hb :
    ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioi S),
      ‖Real.exp (-u / 2) * refinedAppendixRemainder u‖ ≤ M * Real.exp (-u) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      have hu' : S < u := hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hsize u hu'.le) (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_left_comm (Real.exp _) M, ← Real.exp_add, show -u / 2 + -u / 2 = -u by ring]
  have h := MeasureTheory.norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi S).const_mul M) hb
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, integral_exp_neg_Ioi] at h
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm (Real.exp _) M, ← Real.exp_add, show S / 2 + -S = -S / 2 by ring]

/-- At any cutoff with an integrable Gamma remainder, the leading Gamma
kernel cancels the decaying pole integral. The omitted weighted remainder
tail and the integrable Gamma remainder account for the error. -/
private theorem appendix_middle_gamma_pole_eq {c S : ℝ}
    (htail :
      MeasureTheory.IntegrableOn
        (fun y ↦
          splineGammaRemainderKernel y *
            (refinedAppendixRemainder S - refinedAppendixRemainder (S - y)))
        (Set.Ioi 0)) :
    (AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re +
        refinedAppendixZetaGamma c S =
      Real.exp (S / 2) * (refinedAppendixMass - refinedAppendixJump) -
          Real.exp (S / 2) * (∫ u in Set.Ioi S, Real.exp (-u / 2) * refinedAppendixRemainder u) +
        ((2 + c / 2) * refinedAppendixRemainder S +
          ∫ y in Set.Ioi (0 : ℝ),
            splineGammaRemainderKernel y *
              (refinedAppendixRemainder S - refinedAppendixRemainder (S - y))) := by
  let G := refinedAppendixRemainder
  let d (y : ℝ) := G S - G (S - y)
  let w (y : ℝ) := Real.exp (-y / 2)
  let q := splineGammaRemainderKernel
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hcontrols := refined_boundary_controls_certified
  have hwarg (y : ℝ) : -(1 / 2 : ℝ) * y = -y / 2 := by ring
  have hw : MeasureTheory.Integrable w μ := by
    simpa only [w, hwarg, μ, MeasureTheory.IntegrableOn] using
      (integrableOn_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0) 0)
  have hwval : (∫ y, w y ∂μ) = 2 := by
    simpa only [μ, w, hwarg, mul_zero, neg_zero, zero_div, Real.exp_zero,
      show (-1 : ℝ) / -(1 / 2) = 2 by norm_num only] using
      (integral_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0) 0)
  have ht : MeasureTheory.Integrable (fun y ↦ refinedAppendixZetaTest S y * w y) := by
    have hc : Continuous w := by
      unfold w; fun_prop
    exact
      ((continuous_refined_appendix_zeta_test S hcontrols).mul hc).integrable_of_hasCompactSupport
        (compact_support_refined_appendix_zeta_test S).mul_right
  have hrefl : ∀ᵐ y ∂μ, refinedAppendixZetaTest S y * w y = w y * G (S - y) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
      rw [refinedAppendixZetaTest, abs_of_pos hy, mul_comm]
  have hwi : MeasureTheory.Integrable (fun y ↦ w y * G (S - y)) μ :=
    (ht.integrableOn (s := Set.Ioi 0)).congr hrefl
  have hbase : MeasureTheory.Integrable (fun y ↦ w y * d y) μ := by
    apply ((hw.mul_const (G S)).sub hwi).congr
    exact Filter.Eventually.of_forall fun y ↦ (mul_sub (w y) (G S) (G (S - y))).symm
  have hsplit :
    (∫ y, (w y / (1 - Real.exp (-2 * y))) * d y ∂μ) = (∫ y, w y * d y ∂μ) + ∫ y, q y * d y ∂μ := by
    rw [← MeasureTheory.integral_add hbase htail]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    change (Real.exp (-y / 2) / (1 - Real.exp (-2 * y))) * d y = _
    rw [spline_gamma_kernel_split hy, add_mul]
  have hbaseval : (∫ y, w y * d y ∂μ) = 2 * G S - ∫ y, refinedAppendixZetaTest S y * w y ∂μ := by
    simp only [d, mul_sub]
    rw [MeasureTheory.integral_sub (hw.mul_const _) hwi, MeasureTheory.integral_mul_const, hwval, ←
      MeasureTheory.integral_congr_ae hrefl]
  have hmass :=
    MeasureTheory.integral_add_compl (s := Set.Iio S) measurableSet_Iio
      (weighted_refined_appendix_remainder_integrable hcontrols)
  rw [Set.compl_Iio, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici,
    refined_appendix_remainder_mass hcontrols] at hmass
  rw [even_compact_fourier_pole _ (continuous_refined_appendix_zeta_test S hcontrols)
      (compact_support_refined_appendix_zeta_test S) (refined_appendix_zeta_test_even S),
    Complex.ofReal_re, refined_appendix_positive_pole_truncation, eq_sub_of_add_eq hmass, mul_sub]
  change _ + (c / 2 * G S + ∫ y, (w y / (1 - Real.exp (-2 * y))) * d y ∂μ) = _
  rw [hsplit, hbaseval]
  dsimp only [w, μ]
  ring

/-- The Appendix A prime-power lower bound follows from the weighted height,
the integrable Gamma remainder bound, and the inverse-square Fourier budget. -/
theorem refined_zeta_lower_of_gamma_bound (hRH : RiemannHypothesis) {X M B : ℝ} (hX : 0 < X)
    (hsize : ∀ u ≥ Real.log X, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2))
    (hQ :
      MeasureTheory.IntegrableOn
        (fun y ↦
          splineGammaRemainderKernel y *
            (refinedAppendixRemainder (Real.log X) - refinedAppendixRemainder (Real.log X - y)))
        (Set.Ioi 0))
    (hΓ :
      |∫ y in Set.Ioi (0 : ℝ),
            splineGammaRemainderKernel y *
              (refinedAppendixRemainder (Real.log X) - refinedAppendixRemainder (Real.log X - y))| ≤
        B * Real.exp (-Real.log X / 2))
    (hF :
      ∀ t : ℝ,
        ‖splineAngularFourier (refinedAppendixZetaTest (Real.log X)) t‖ ≤
          (3800 / 231) / (1 / 4 + t ^ 2)) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + (2 * M + B) * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  let S := Real.log X
  have hc := continuous_refined_appendix_zeta_test S refined_boundary_controls_certified
  have hF₀ : (0 : ℝ) ≤ 3800 / 231 := by norm_num only
  have hId :=
    refined_zeta_identity_of_complex hRH (refined_appendix_gamma_pair_re hc hF₀ hF)
      (refined_appendix_complex_formula hRH hc hF₀ hF)
  have hz := (le_abs_self _).trans (abs_refined_zeta_zero_term_le hRH hF₀ hF)
  have ht := (le_abs_self _).trans (appendix_pole_tail_le (S := S) hsize)
  have hg := (abs_le.mp hΓ).1
  have hb :=
    (abs_le.mp
        ((abs_mul _ _).le.trans
          (mul_le_mul refined_zeta_digamma_constant_le (hsize S le_rfl) (abs_nonneg _)
            zero_le_one))).1
  have hroot : Real.exp (S / 2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX, div_eq_mul_inv, one_div]
  unfold refinedAppendixZetaIdentity at hId
  rw [hId, appendix_middle_gamma_pole_eq hQ, hroot]
  rw [hroot] at ht
  dsimp only [S] at ht hb ⊢
  linarith only [hz, ht, hg, hb]

/-- The Appendix A prime-power lower bound at an arbitrary positive cutoff
follows from a weighted height, a weighted difference bound, and the
inverse-square Fourier budget. The pole and Gamma error is `(2 * M + K / 2) / sqrt X`. -/
theorem refined_zeta_lower_of_weighted_bounds (hRH : RiemannHypothesis) {X M K : ℝ} (hX : 0 < X)
    (hK : 0 ≤ K) (hsize : ∀ u ≥ Real.log X, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2))
    (hdiff :
      ∀ y > 0,
        |refinedAppendixRemainder (Real.log X) - refinedAppendixRemainder (Real.log X - y)| ≤
          2 * K * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1))
    (hF :
      ∀ t : ℝ,
        ‖splineAngularFourier (refinedAppendixZetaTest (Real.log X)) t‖ ≤
          (3800 / 231) / (1 / 4 + t ^ 2)) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + (2 * M + K / 2) * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  refine
    refined_zeta_lower_of_gamma_bound hRH hX hsize ?_ (appendix_gamma_integral_half hK hdiff) hF
  let S := Real.log X
  let d (y : ℝ) := refinedAppendixRemainder S - refinedAppendixRemainder (S - y)
  have hG := continuous_refined_appendix_remainder refined_boundary_controls_certified
  have hq : Measurable splineGammaRemainderKernel := by
    unfold splineGammaRemainderKernel; fun_prop
  have hd : Continuous d := continuous_const.sub (hG.comp (continuous_const.sub continuous_id))
  have hdom :
    MeasureTheory.IntegrableOn (fun y ↦ (2 * K * Real.exp (-S / 2)) * Real.exp (-2 * y))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0) 0).const_mul _
  exact
    hdom.mono' (hq.mul hd.measurable).aestronglyMeasurable
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
        spline_gamma_dom hK hy (hdiff y hy))

end PseudoPrime.PrimeTestBounds.MillerRabin
