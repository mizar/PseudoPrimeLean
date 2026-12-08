/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import PseudoPrime.AnalyticNumberTheory.Gamma.NumericalDigammaBounds
import PseudoPrime.AnalyticNumberTheory.Gamma.RealDigammaLogUpper
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailKernelDifference
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleOverlapMass
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Spatial bounds for the signed middle-range Gamma term -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Bound the cosine increment by a rescaled Cauchy numerator. -/
private theorem cosine_increment_cauchy (v : ℝ) : (1 - Real.cos v) * (1 + v ^ 2) ≤ 4 * v ^ 2 := by
  have h₀ := sub_nonneg.mpr (Real.cos_le_one v)
  have h₂ : 1 - Real.cos v ≤ 2 := by linarith only [Real.neg_one_le_cos v]
  rcases le_or_gt (v ^ 2) 1 with h | h
  · calc
      _ ≤ (1 - Real.cos v) * 2 := mul_le_mul_of_nonneg_left (by linarith only [h]) h₀
      _ ≤ _ := by linarith only [Real.one_sub_sq_div_two_le_cos (x := v), sq_nonneg v]
  · calc
      _ ≤ 2 * (1 + v ^ 2) := mul_le_mul_of_nonneg_right h₂ (add_nonneg zero_le_one (sq_nonneg v))
      _ ≤ _ := by linarith only [h]

/-- Dominate the Fourier integrand of the cosine difference by a rescaled Cauchy density. -/
private theorem cosine_difference_majorize {K : ℝ} (hK : 0 ≤ K) {W t y : ℝ}
    (hW : |W| ≤ K / (1 / 4 + t ^ 2)) :
    ‖(1 - Real.cos (t * y)) * W‖ ≤ (4 * K * y ^ 2) * (1 + (y * t) ^ 2)⁻¹ := by
  have hc := sub_nonneg.mpr (Real.cos_le_one (t * y))
  have ha : 0 < (1 / 4 : ℝ) + t ^ 2 := add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t)
  have hb : 0 < (1 : ℝ) + (y * t) ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, ← div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hW hc).trans ?_
  apply (le_div_iff₀ hb).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ ha).mpr
  calc
    _ = ((1 - Real.cos (t * y)) * (1 + (t * y) ^ 2)) * K := by ring
    _ ≤ (4 * (t * y) ^ 2) * K := mul_le_mul_of_nonneg_right (cosine_increment_cauchy _) hK
    _ ≤ _ := by nlinarith only [mul_nonneg hK (sq_nonneg y)]

/-- An even test with inverse-square angular Fourier decay has a linear
bound on its difference from the value at zero. -/
private theorem spline_origin_difference {f : ℝ → ℝ} {K y : ℝ} (hK : 0 ≤ K) (hy : 0 < y)
    (he : Function.Even f) (hc : Continuous f) (hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)))
    (hdecay : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    2 * |f 0 - f y| ≤ 4 * K * y := by
  have hcont : Continuous (splineAngularFourier f) := by
    unfold splineAngularFourier
    exact
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
            hi).comp
        (continuous_id.div_const _)
  have hF := (refined_gamma_fourier_moments hK hcont.measurable hdecay).1
  have h :=
    MeasureTheory.norm_integral_le_of_norm_le
      ((integrable_inv_one_add_mul_sq hy.ne').const_mul (4 * K * y ^ 2))
      (Filter.Eventually.of_forall fun t ↦
        cosine_difference_majorize (y := y) hK
          ((Complex.abs_re_le_norm (splineAngularFourier f t)).trans (hdecay t)))
  rw [refined_cosine_difference he hi (Complex.continuous_ofReal.comp hc) hF, Real.norm_eq_abs,
    abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), MeasureTheory.integral_const_mul,
    integral_univ_inv_one_add_mul_sq, abs_of_pos hy] at h
  apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
  convert h using 1
  · ring
  · field_simp [hy.ne']

/-- The symmetric difference of the translated correlation vanishes at
least linearly at the origin, uniformly in the cutoff. -/
private theorem refined_mid_gamma_origin_diff {S y : ℝ} (hy : 0 < y)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
    |2 * F S - F (S - y) - F (S + y)| ≤ 30 * y := by
  let e : ℝ := 155 / 10 ^ 8
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  have hc : Continuous f := continuous_refined_signed_test e S
  have hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) :=
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      ((refined_signed_test_compact_at e S).comp_left Complex.ofReal_zero)
  have hd :=
    spline_origin_difference (by norm_num only : (0 : ℝ) ≤ 7.44) hy (spline_signed_test_even _ _) hc
      hi (fun t ↦ (refined_signed_fourier_le_corr e S t).trans (hFourier t))
  change 2 * |f 0 - f y| ≤ _ at hd
  have hDiff :
    2 * (f 0 - f y) =
      2 * refinedSplineTranslatedKernel e S - refinedSplineTranslatedKernel e (S - y) -
        refinedSplineTranslatedKernel e (S + y) := by
    dsimp only [f]
    rw [refined_mid_test_origin]
    rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution]
    ring
  dsimp only
  change |2 * refinedSplineTranslatedKernel e S - _ - _| ≤ _
  rw [← hDiff, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact hd.trans (by linarith only [hy])

/-- On the first half unit the Gamma kernel is at most the reciprocal distance to zero. -/
private theorem gamma_kernel_inv {y : ℝ} (hy : 0 < y) (hh : y ≤ 1 / 2) :
    refinedZetaGammaKernel y ≤ y⁻¹ := by
  have hp : 0 < 1 + 2 * y := by linarith only [hy]
  have hInv : Real.exp (-2 * y) ≤ 1 / (1 + 2 * y) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (by simpa only [add_comm] using Real.add_one_le_exp (2 * y))
  have hDen : y ≤ 1 - Real.exp (-2 * y) := by
    have h :=
      (div_le_iff₀ hp).mpr
        (show (1 : ℝ) ≤ (1 - y) * (1 + 2 * y) by
          nlinarith only [mul_nonneg hy.le (show 0 ≤ 1 - 2 * y by linarith only [hh])])
    linarith only [hInv.trans h]
  unfold refinedZetaGammaKernel
  calc
    _ ≤ Real.exp (-y / 2) / y := div_le_div_of_nonneg_left (Real.exp_nonneg _) hy hDen
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hy])) hy.le

/-- Write the signed spatial integrand as a measurable function of the displacement. -/
private noncomputable def middleGammaIntegrand (S y : ℝ) : ℝ :=
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  refinedZetaGammaKernel y * (2 * F S - F (S - y) - F (S + y))

/-- Three translated values of the continuous correlation and the Gamma kernel
give a measurable integrand, including the convention at zero. -/
private theorem middle_gamma_measurable (S : ℝ) : Measurable (middleGammaIntegrand S) := by
  let e : ℝ := 155 / 10 ^ 8
  have hc := continuous_refined_spline_linear
  have hp :
    Continuous (fun p : ℝ × ℝ ↦ refinedSplineLinear p.2 * refinedSplineLinear (p.1 - e - p.2)) := by
    fun_prop
  have hF : Measurable (refinedSplineTranslatedKernel e) :=
    hp.measurable.stronglyMeasurable.integral_prod_right'.measurable
  unfold middleGammaIntegrand refinedZetaGammaKernel
  dsimp only
  change
    Measurable
      (fun y ↦
        _ *
          (2 * refinedSplineTranslatedKernel e S - refinedSplineTranslatedKernel e (S - y) -
            refinedSplineTranslatedKernel e (S + y)))
  fun_prop

/-- Integrate an absolute majorant on a measurable set. -/
private theorem integrate_gamma_majorant {f g : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (hf : Measurable f) (hg : MeasureTheory.IntegrableOn g I) (h : ∀ y ∈ I, ‖f y‖ ≤ g y) :
    MeasureTheory.IntegrableOn f I ∧ ‖∫ y in I, f y‖ ≤ ∫ y in I, g y := by
  have hAE : ∀ᵐ y ∂MeasureTheory.volume.restrict I, ‖f y‖ ≤ g y :=
    (MeasureTheory.ae_restrict_iff' hI).2 (Filter.Eventually.of_forall h)
  refine ⟨hg.mono' hf.aestronglyMeasurable hAE, ?_⟩
  exact MeasureTheory.norm_integral_le_of_norm_le hg hAE

/-- The linear cancellation bounds the first band by its length times 30. -/
private theorem middle_gamma_first_band (S : ℝ)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    MeasureTheory.IntegrableOn (middleGammaIntegrand S) (Set.Ioc 0 (1 / 10 ^ 5)) ∧
      ‖∫ y in Set.Ioc 0 (1 / 10 ^ 5), middleGammaIntegrand S y‖ ≤ 0.0003 := by
  let a : ℝ := 1 / 10 ^ 5
  have hb :=
    integrate_gamma_majorant (I := Set.Ioc 0 a) measurableSet_Ioc (middle_gamma_measurable S) (g :=
      fun _ ↦ 30)
      (MeasureTheory.integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set
        Set.Ioc_subset_Icc_self)
      (fun y hy ↦ by
        have hy₀ : 0 < y := hy.1
        have hy₁ : y ≤ 1 / 2 := hy.2.trans (by norm_num only [a])
        rw [Real.norm_eq_abs, middleGammaIntegrand, abs_mul,
          abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy₀)]
        exact
          (mul_le_mul (gamma_kernel_inv hy₀ hy₁) (refined_mid_gamma_origin_diff hy₀ hFourier)
                (abs_nonneg _) (inv_nonneg.mpr hy₀.le)).trans_eq
            (by field_simp [hy₀.ne']))
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, sub_zero,
    max_eq_left (by norm_num only [a])]
  norm_num only [a]

/-- The weighted correlation bound controls the second difference up to half a unit. -/
private theorem middle_gamma_weighted_diff {S y : ℝ} (hy : 0 < y) (hh : y ≤ 1 / 2) :
    let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
    |2 * F S - F (S - y) - F (S + y)| ≤ 740 * Real.exp (-S / 2) := by
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  change |2 * F S - F (S - y) - F (S + y)| ≤ _
  have h₁ : Real.exp (y / 2) ≤ 2 := by
    exact
      (Real.exp_bound_div_one_sub_of_interval (by linarith only [hy]) (by linarith only [hh])).trans
        ((div_le_iff₀ (by linarith only [hh])).mpr (by linarith only [hh]))
  have h₂ : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy])
  have hminus : |F (S - y)| ≤ 296 * Real.exp (-S / 2) := by
    refine (refined_mid_kernel_weighted _).trans ?_
    rw [show -(S - y) / 2 = -S / 2 + y / 2 by ring, Real.exp_add, ← mul_assoc]
    nlinarith only [mul_nonneg (Real.exp_nonneg (-S / 2)) (sub_nonneg.mpr h₁)]
  have hplus : |F (S + y)| ≤ 148 * Real.exp (-S / 2) := by
    refine (refined_mid_kernel_weighted _).trans ?_
    rw [show -(S + y) / 2 = -S / 2 + -y / 2 by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num only) (Real.exp_nonneg _)) h₂
  have hS : |F S| ≤ 148 * Real.exp (-S / 2) := refined_mid_kernel_weighted S
  calc
    _ ≤ (2 * |F S| + |F (S - y)|) + |F (S + y)| := by
      refine (abs_sub_le _ 0 _).trans ?_
      rw [sub_zero, zero_sub, abs_neg]
      refine add_le_add ((abs_sub_le _ 0 _).trans ?_) le_rfl
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by linarith only [hS, hminus, hplus]

/-- The second band has a logarithmic integral and needs no numerical quadrature. -/
private theorem middle_gamma_second_band (S : ℝ) :
    MeasureTheory.IntegrableOn (middleGammaIntegrand S) (Set.Ioc (1 / 10 ^ 5) (1 / 2)) ∧
      ‖∫ y in Set.Ioc (1 / 10 ^ 5) (1 / 2), middleGammaIntegrand S y‖ ≤
        11840 * Real.exp (-S / 2) := by
  let a : ℝ := 1 / 10 ^ 5
  have ha : 0 < a := by norm_num only [a]
  have hab : a ≤ 1 / 2 := by norm_num only [a]
  have hi : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioc a (1 / 2)) := by
    exact
      (ContinuousOn.integrableOn_Icc
            (continuousOn_inv₀.mono (fun y hy ↦ (ha.trans_le hy.1).ne'))).mono_set
        Set.Ioc_subset_Icc_self
  have hb :=
    integrate_gamma_majorant measurableSet_Ioc (middle_gamma_measurable S)
      (hi.const_mul (740 * Real.exp (-S / 2)))
      (fun y hy ↦ by
        have hy₀ := ha.trans hy.1
        rw [Real.norm_eq_abs, middleGammaIntegrand, abs_mul,
          abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy₀), mul_comm _ y⁻¹]
        exact
          mul_le_mul (gamma_kernel_inv hy₀ hy.2) (middle_gamma_weighted_diff hy₀ hy.2)
            (abs_nonneg _) (inv_nonneg.mpr hy₀.le))
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (by norm_num only)]
  have he : ((1 / 2 : ℝ) / a) ≤ Real.exp 16 := by
    rw [show (16 : ℝ) = (16 : ℕ) * (1 : ℝ) by norm_num only, Real.exp_natCast_mul]
    exact
      (by norm_num only [a] : (1 / 2 : ℝ) / a ≤ 2 ^ 16).trans
        (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 16)
  have hl := (Real.log_le_iff_le_exp (div_pos (by norm_num only) ha)).mpr he
  nlinarith only [mul_nonneg (Real.exp_nonneg (-S / 2)) (sub_nonneg.mpr hl)]

/-- Majorize the unshifted and right-shifted terms by a common exponential on the tail. -/
private theorem middle_gamma_forward {S y : ℝ} (hy : 1 / 2 ≤ y) :
    let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
    let k := refinedZetaGammaKernel y
    |k * (2 * F S)| + |k * F (S + y)| ≤ 888 * Real.exp (-S / 2) * Real.exp (-y / 2) := by
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  have hy₀ := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hy
  have hS : |F S| ≤ 148 * Real.exp (-S / 2) := refined_mid_kernel_weighted S
  have hplus : |F (S + y)| ≤ 148 * Real.exp (-S / 2) := by
    refine (refined_mid_kernel_weighted _).trans ?_
    exact
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy₀])) (by norm_num only)
  dsimp only
  change |refinedZetaGammaKernel y * (2 * F S)| + |refinedZetaGammaKernel y * F (S + y)| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
    abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy₀), ← mul_add]
  refine
    (mul_le_mul (refined_mid_gamma_kernel_le hy)
          (show 2 * |F S| + |F (S + y)| ≤ 444 * Real.exp (-S / 2) by linarith only [hS, hplus])
          (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _))
          (mul_nonneg zero_le_two (Real.exp_nonneg _))).trans_eq
      ?_
  ring

/-- Integrate the tail majorant using the exact length of the correlation's support
and the integral of a decaying exponential. -/
private theorem middle_gamma_last_band (S : ℝ) :
    MeasureTheory.IntegrableOn (middleGammaIntegrand S) (Set.Ioi (1 / 2)) ∧
      ‖∫ y in Set.Ioi (1 / 2), middleGammaIntegrand S y‖ ≤ 18500 * Real.exp (-S / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  let F := refinedSplineTranslatedKernel e
  let I := Set.Icc (S - 50 - e) (S + 13 / 2 - e)
  let A := 296 * Real.exp (-S / 2)
  let B := 888 * Real.exp (-S / 2)
  let g := I.indicator (fun _ : ℝ ↦ A)
  let h (y : ℝ) := B * Real.exp (-y / 2)
  have hg : MeasureTheory.Integrable g :=
    (MeasureTheory.integrableOn_const (s := I) (C := A)
          isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hExp : MeasureTheory.IntegrableOn (fun y : ℝ ↦ Real.exp (-y / 2)) (Set.Ioi (1 / 2)) := by
    have hfn (y : ℝ) : -(1 / 2 : ℝ) * y = -y / 2 := by ring
    simpa only [hfn] using (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num only) (1 / 2))
  have hh : MeasureTheory.IntegrableOn h (Set.Ioi (1 / 2)) := hExp.const_mul B
  have hback (y : ℝ) (hy : 1 / 2 < y) : |refinedZetaGammaKernel y * F (S - y)| ≤ g y := by
    by_cases hI : y ∈ I
    · change _ ≤ I.indicator (fun _ ↦ A) y
      rw [Set.indicator_of_mem hI]
      exact refined_mid_gamma_band hy.le
    change _ ≤ I.indicator (fun _ ↦ A) y
    rw [Set.indicator_of_notMem hI]
    have hz : F (S - y) = 0 := by
      apply refined_spline_translated_kernel_zero
      rcases not_and_or.mp hI with hl | hr
      · exact Or.inr (by linarith only [not_le.mp hl])
      · exact Or.inl (by linarith only [not_le.mp hr])
    rw [hz, mul_zero, abs_zero]
  have htail :=
    integrate_gamma_majorant measurableSet_Ioi (middle_gamma_measurable S) (hg.integrableOn.add hh)
      (fun y hy ↦ by
        have hy' : (1 / 2 : ℝ) < y := hy
        let k := refinedZetaGammaKernel y
        change ‖k * (2 * F S - F (S - y) - F (S + y))‖ ≤ g y + h y
        rw [Real.norm_eq_abs, mul_sub, mul_sub]
        have htri :
          |k * (2 * F S) - k * F (S - y) - k * F (S + y)| ≤
            |k * (2 * F S)| + |k * F (S - y)| + |k * F (S + y)| := by
          refine (abs_sub_le _ 0 _).trans ?_
          rw [sub_zero, zero_sub, abs_neg]
          exact
            add_le_add
              (by
                simpa only [sub_zero, zero_sub, abs_neg] using
                  (abs_sub_le (k * (2 * F S)) 0 (k * F (S - y))))
              le_rfl
        have hf : |k * (2 * F S)| + |k * F (S + y)| ≤ h y := middle_gamma_forward (S := S) hy'.le
        have hb : |k * F (S - y)| ≤ g y := hback y hy'
        exact htri.trans (by linarith only [hb, hf]))
  refine ⟨htail.1, htail.2.trans ?_⟩
  change (∫ y in Set.Ioi (1 / 2), g y + h y) ≤ _
  rw [MeasureTheory.integral_add hg.integrableOn hh]
  have hgBound : (∫ y in Set.Ioi (1 / 2), g y) ≤ A * (113 / 2) := by
    have hg₀ (y : ℝ) : 0 ≤ g y :=
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by norm_num only) (Real.exp_nonneg _)) _
    refine (MeasureTheory.setIntegral_le_integral hg (Filter.Eventually.of_forall hg₀)).trans_eq ?_
    dsimp only [g, I]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, smul_eq_mul, show S + 13 / 2 - e - (S - 50 - e) = 113 / 2 by ring,
      max_eq_left (by norm_num only)]
    ring
  have hhBound : (∫ y in Set.Ioi (1 / 2), h y) ≤ B * 2 := by
    have hfn (y : ℝ) : -(1 / 2 : ℝ) * y = -y / 2 := by ring
    have hx := integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num only) (1 / 2)
    simp only [hfn] at hx
    have hx' : (∫ y in Set.Ioi (1 / 2), Real.exp (-y / 2)) = 2 * Real.exp (-1 / 4) := by
      rw [hx]
      ring_nf
    dsimp only [h]
    rw [MeasureTheory.integral_const_mul, hx']
    have hl := Real.exp_le_one_iff.mpr (by norm_num only : (-1 / 4 : ℝ) ≤ 0)
    exact
      mul_le_mul_of_nonneg_left (by linarith only [hl])
        (mul_nonneg (by norm_num only [B]) (Real.exp_nonneg _))
  dsimp only [A, B] at hgBound hhBound
  linarith only [hgBound, hhBound]

/-- The three integrable bands give a spatial bound before adding the
local digamma contribution. -/
private theorem middle_gamma_integral_le (S : ℝ)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    (∫ y in Set.Ioi (0 : ℝ), middleGammaIntegrand S y) ≤ 0.0003 + 30340 * Real.exp (-S / 2) := by
  obtain ⟨h₁, hb₁⟩ := middle_gamma_first_band S hFourier
  obtain ⟨h₂, hb₂⟩ := middle_gamma_second_band S
  obtain ⟨h₃, hb₃⟩ := middle_gamma_last_band S
  have ha : (0 : ℝ) ≤ 1 / 10 ^ 5 := by norm_num only
  have hb : (1 / 10 ^ 5 : ℝ) ≤ 1 / 2 := by norm_num only
  have hi : MeasureTheory.IntegrableOn (middleGammaIntegrand S) (Set.Ioc 0 (1 / 2)) :=
    Set.Ioc_union_Ioc_eq_Ioc ha hb ▸ h₁.union h₂
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num only : (0 : ℝ) ≤ 1 / 2),
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi h₃, ←
    Set.Ioc_union_Ioc_eq_Ioc ha hb,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂]
  rw [Real.norm_eq_abs] at hb₁ hb₂ hb₃
  linarith only [(abs_le.mp hb₁).2, (abs_le.mp hb₂).2, (abs_le.mp hb₃).2]

/-- Above the middle cutoff, the signed Gamma contribution is at most 0.045.
The proof combines Fourier cancellation at zero with the weighted correlation envelope. -/
theorem refined_mid_gamma_le {S : ℝ} (hS : 28.251 ≤ S)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) S
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re ≤
      0.045 := by
  dsimp only
  rw [refined_mid_gamma_spatial (by norm_num only : (0 : ℝ) ≤ 7.44) hFourier]
  have hcoeff : (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi ≤ 0 := by
    have hd :=
      AnalyticNumberTheory.Gamma.re_digamma_mono_of_pos (by norm_num only : (0 : ℝ) < 1 / 4)
        (by norm_num only : (1 / 4 : ℝ) ≤ 1)
    have he := AnalyticNumberTheory.Gamma.real_digamma_le_log (by norm_num only : (1 / 2 : ℝ) ≤ 1)
    rw [Real.log_one] at he
    exact
      sub_nonpos.mpr ((hd.trans he).trans (Real.log_nonneg (by linarith only [Real.pi_gt_three])))
  refine
    (add_le_of_nonpos_left
          (mul_nonpos_of_nonpos_of_nonneg hcoeff (refined_mid_kernel_edge_nonneg hS))).trans
      ?_
  change (∫ y in Set.Ioi (0 : ℝ), middleGammaIntegrand S y) ≤ _
  have hB := middle_gamma_integral_le S hFourier
  have he : Real.exp (-S / 2) ≤ 1 / 10 ^ 6 := by
    have hpow : (10 : ℝ) ^ 6 ≤ Real.exp 14 := by
      rw [show (14 : ℝ) = (14 : ℕ) * (1 : ℝ) by norm_num only, Real.exp_natCast_mul]
      exact
        (by norm_num only : (10 : ℝ) ^ 6 ≤ 2.7 ^ 14).trans
          (pow_le_pow_left₀ (by norm_num only)
            ((by norm_num only : (2.7 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 14)
    refine (Real.exp_le_exp.mpr (show -S / 2 ≤ -14 by linarith only [hS])).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num only) hpow
  linarith only [hB, he]

/-- At cutoff 23 the exponential factor is already below `1 / 90000`. -/
theorem refined_mid_exp23_le {S : ℝ} (hS : 23 ≤ S) : Real.exp (-S / 2) ≤ 1 / 90000 := by
  have hp : (2.7 : ℝ) ^ 11 ≤ Real.exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num only, Real.exp_natCast_mul]
    exact
      pow_le_pow_left₀ (by norm_num only)
        ((by norm_num only : (2.7 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 11
  have hh : (1.625 : ℝ) ≤ Real.exp (1 / 2) :=
    (by norm_num only : (1.625 : ℝ) ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2).trans
      (Real.quadratic_le_exp_of_nonneg (by norm_num only))
  have he : (90000 : ℝ) ≤ Real.exp (S / 2) := by
    calc
      _ ≤ (2.7 : ℝ) ^ 11 * 1.625 := by norm_num only
      _ ≤ Real.exp 11 * Real.exp (1 / 2) := mul_le_mul hp hh (by norm_num only) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hS])
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num only) he

/-- At cutoff 23 or above, the signed Gamma term is bounded by 0.35
without a sign assumption on the translated kernel at the origin. -/
theorem refined_mid_gamma_low_le {S : ℝ} (hS : 23 ≤ S)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) S
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re ≤
      0.35 := by
  dsimp only
  rw [refined_mid_gamma_spatial (by norm_num only : (0 : ℝ) ≤ 7.44) hFourier]
  let c := (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  change c * F S + (∫ y in Set.Ioi (0 : ℝ), middleGammaIntegrand S y) ≤ _
  have hc : |c| ≤ 6 := by
    have h := abs_le.mp refined_zeta_digamma_constant_le
    dsimp only [c]
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hloc : c * F S ≤ 888 * Real.exp (-S / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine
      (mul_le_mul hc (refined_mid_kernel_weighted S) (abs_nonneg _) (by norm_num only)).trans_eq ?_
    ring
  linarith only [hloc, middle_gamma_integral_le S hFourier, refined_mid_exp23_le hS]

/-- The weighted low-range kernel bound controls the conductor term at
`X = c * L^2` by an affine function of the logarithmic cutoff. -/
theorem refined_mid_conductor_low_le {L c : ℝ} (hL : 0 < L) (hc : 0.2699 ≤ c)
    (hS : 23 ≤ Real.log (c * L ^ 2)) :
    let S := Real.log (c * L ^ 2)
    (2 * L / 3) * refinedSplineTranslatedKernel (155 / 10 ^ 8) S ≤
      1.285 * (61 + 2.47 * (S - 23)) := by
  let S := Real.log (c * L ^ 2)
  have hc₀ := (by norm_num only : (0 : ℝ) < 0.2699).trans_le hc
  have hr := Real.sqrt_pos.mpr hc₀
  have hx := mul_pos hc₀ (sq_pos_of_pos hL)
  have hexp : Real.exp (S / 2) = Real.sqrt c * L := by
    rw [← Real.sqrt_sq hL.le, ← Real.sqrt_mul hc₀.le]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, div_eq_mul_one_div]
  have hroot : (0.519 : ℝ) ≤ Real.sqrt c :=
    ((Real.le_sqrt (by norm_num only) (by norm_num only)).mpr
          (by norm_num only : (0.519 : ℝ) ^ 2 ≤ 0.2699)).trans
      (Real.sqrt_le_sqrt hc)
  have hcoef : (2 : ℝ) / (3 * Real.sqrt c) ≤ 1.285 :=
    (div_le_iff₀ (mul_pos (by norm_num only) hr)).mpr (by linarith only [hroot])
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  change (2 * L / 3) * F S ≤ _
  calc
    _ ≤ (2 * L / 3) * |F S| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hL])
    _ = (2 / (3 * Real.sqrt c)) * (|F S| * Real.exp (S / 2)) := by
      rw [hexp]
      field_simp [hr.ne']
    _ ≤ _ :=
      mul_le_mul hcoef (refined_low_kernel_weighted_le hS)
        (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (by norm_num only)

/-- The mirror sum has absolute value at most 1.34 at cutoffs from 23.
The trace bound and a harmonic sum control all indices in its support. -/
theorem refined_mid_mirror_abs_le {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hS : 23 ≤ Real.log X) :
    |refinedMidMirrorSum hp hq hr X| ≤ 1.34 := by
  let S := Real.log X
  let N := ⌊Real.exp (50 + 155 / 10 ^ 8 - S)⌋₊
  let A := Real.exp (-S / 2)
  let T := splinePairTrace hp hq hr
  let F := refinedSplineTranslatedKernel (155 / 10 ^ 8)
  have hN : (N : ℝ) ≤ Real.exp 28 :=
    (Nat.floor_le (Real.exp_nonneg _)).trans
      (Real.exp_le_exp.mpr
        (by
          change (23 : ℝ) ≤ S at hS; linarith only [hS]))
  have hLog (m : ℕ) (hm : 0 < m) (h : m ≤ N) : Real.log (m : ℝ) ≤ 28 :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm)).mpr ((Nat.cast_le.mpr h).trans hN)
  have hHar : (∑ m ∈ Finset.Ioc 0 N, (m : ℝ)⁻¹) ≤ 29 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Finset.Ioc_self, Finset.sum_empty]
      norm_num only
    have heq : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_Icc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [heq, ←
      show (harmonic N : ℝ) = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]]
    exact (harmonic_le_one_add_log N).trans (by linarith only [hLog N h le_rfl])
  have hTerm (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
    |(ArithmeticFunction.vonMangoldt m / Real.sqrt m) * (T m * F (S + Real.log m))| ≤
      (4144 * A) * (m : ℝ)⁻¹ := by
    have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1
    have hlog := hLog m (Finset.mem_Ioc.mp hm).1 (Finset.mem_Ioc.mp hm).2
    have hs := Real.sqrt_pos.mpr hm₀
    have ht : |T m| ≤ 1 := by
      obtain ⟨ha, hb⟩ := spline_pair_trace_bounds hp hq hr m
      exact abs_le.mpr ⟨(by norm_num only : (-1 : ℝ) ≤ -1 / 3).trans ha, hb⟩
    have he : Real.exp (-Real.log (m : ℝ) / 2) = (Real.sqrt m)⁻¹ := by
      rw [neg_div, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm₀, div_eq_mul_one_div]
    have hF := refined_mid_kernel_weighted (S + Real.log m)
    rw [show -(S + Real.log (m : ℝ)) / 2 = -S / 2 + -Real.log m / 2 by ring, Real.exp_add, he, ←
      mul_assoc] at hF
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg hs.le]
    have hmang := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    calc
      _ ≤ (28 / Real.sqrt m) * (1 * ((148 * A) * (Real.sqrt m)⁻¹)) :=
        mul_le_mul (div_le_div_of_nonneg_right hmang hs.le)
          (mul_le_mul ht hF (abs_nonneg _) zero_le_one) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (div_nonneg (by norm_num only) hs.le)
      _ = (4144 * A) * ((Real.sqrt m) ^ 2)⁻¹ := by
        rw [← inv_pow, pow_two]
        ring
      _ = _ := by rw [Real.sq_sqrt hm₀.le]
  change
    |∑ m ∈ Finset.Ioc 0 N,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * (T m * F (S + Real.log m))| ≤
      _
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hTerm)).trans ?_
  rw [← Finset.mul_sum]
  have hh :=
    mul_le_mul_of_nonneg_left hHar
      (mul_nonneg (by norm_num only) (Real.exp_nonneg (-S / 2)) : 0 ≤ 4144 * A)
  exact
    hh.trans
      (by
        have he := refined_mid_exp23_le hS; dsimp only [A, S] at *; linarith only [he])

/-- In the low interval, the full signed archimedean and mirror correction
is at most the affine conductor bound plus 1.7. -/
theorem refined_mid_arch_low_le {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n)
    (hc : 0.2699 ≤ c) (hS : 23 ≤ Real.log X)
    (hFourier :
      ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2)) :
    refinedMidArchCorrection hp hq hr n X ≤ 1.285 * (61 + 2.47 * (Real.log X - 23)) + 1.7 := by
  have hC := refined_mid_conductor_low_le hL hc (hX ▸ hS)
  dsimp only at hC
  rw [← hX] at hC
  have hΓ := refined_mid_gamma_low_le hS hFourier
  have hM := (abs_le.mp (refined_mid_mirror_abs_le hp hq hr hS)).1
  dsimp only [refinedMidArchCorrection]
  dsimp only at hΓ
  linarith only [hC, hΓ, hM]

/-- The archimedean and overlap allowances leave a saving that grows
linearly with the cutoff across the low range. -/
private theorem refined_mid_low_balance {S : ℝ} (hS : 23 ≤ S) (hU : S ≤ 28.251) :
    1.285 * (61 + 2.47 * (S - 23)) + 1.7 + 8.96 * (28.252 - S) - 153.846 +
        refinedMidEnvelopeError S <
      -(1 + 3 * (S - 23)) := by
  have hchord : S * (S - 3) ≤ 460 + 48.251 * (S - 23) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hU)]
  have hE := (mid_quadratic_upper hS).trans (mul_le_mul_of_nonneg_left hchord (by norm_num only))
  rw [refinedMidEnvelopeError]
  linarith only [hE, refined_mid_exp23_le hS, hS]

/-- Under GRH and the uniform all-pass hypothesis, the low-range upper
bound saves the lower envelope error and an affine function of the cutoff. -/
theorem refined_mid_prime_upper_low_tight {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n) (hc : 0.2699 ≤ c)
    (hS : 23 ≤ Real.log X) (hU : Real.log X ≤ 28.251)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X <
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 -
        (refinedMidEnvelopeError (Real.log X) + 1 + 3 * (Real.log X - 23)) := by
  have hX₀ : 0 < X :=
    hX ▸ mul_pos ((by norm_num only : (0 : ℝ) < 0.2699).trans_le hc) (sq_pos_of_pos hL)
  have hDef : 2 * refinedMidCorrDeficit hp hq hr ≤ 8.96 * (28.252 - Real.log X) := by
    rcases lt_or_ge (Real.log X) 28.25 with hcut | hcut
    · have hXle : X ≤ Real.exp (113 / 4) := by
        rw [← Real.exp_log hX₀]
        exact Real.exp_le_exp.mpr (by linarith only [hcut])
      have hψ :=
        AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error hGRH.riemann hX₀ hXle hS
          (by
            rw [Real.log_exp]; norm_num only)
      rw [Real.log_exp] at hψ
      have hdef :=
        refined_mid_corr_deficit_le hn ho hu hprod hp hq hr hX₀ hpass
          (fun _ hu' ↦
            refined_mid_corr_height_of_mass refined_mid_overlap_mass_certified (hS.trans hu'.1.le))
      linarith only [hdef, (abs_lt.mp hψ).2]
    · rw [refined_mid_corr_deficit_zero hn ho hu hprod hp hq hr hX₀ (by linarith only [hcut]) hpass,
        mul_zero]
      linarith only [hU]
  have hmain := refined_mid_prime_upper_with_terms hGRH hn ho hu hprod hp hq hr hpass hF hpole
  have harch := refined_mid_arch_low_le hp hq hr hX hL hc hS hF
  dsimp only [refinedMidArchCorrection] at hmain harch
  linarith only [hmain, harch, hDef, refined_mid_low_balance hS hU]

/-- The stronger affine saving implies the original half-unit saving in
the low-range prime-sum upper bound. -/
theorem refined_mid_prime_upper_low {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n) (hc : 0.2699 ≤ c)
    (hS : 23 ≤ Real.log X) (hU : Real.log X ≤ 28.251)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X <
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 -
        (refinedMidEnvelopeError (Real.log X) + 0.5) := by
  exact
    (refined_mid_prime_upper_low_tight hGRH hn ho hu hprod hp hq hr hX hL hc hS hU hpass hF
          hpole).trans_le
      (by linarith only [hS])

end PseudoPrime.PrimeTestBounds.MillerRabin
