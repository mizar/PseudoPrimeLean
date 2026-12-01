/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Fourier.FourierTransform

/-! # Uniform norm bound for the Miller–Rabin dual Fourier multiplier -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem dual_sq_le (u : ℝ) :
    let b := Real.log (201 / 100)
    4 * ((4 / 3 : ℝ) ^ 2 + (67 / 100) ^ 2 - 2 * (4 / 3) * (67 / 100) * Real.cos (b * u)) /
        (1 + u ^ 2) ≤
      (199 / 150 : ℝ) ^ 2 := by
  let b := Real.log (201 / 100)
  have hb : b < 7 / 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num only)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 7 / 10) 5
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial] at h
    linarith only [h]
  have hbn : 0 ≤ b := Real.log_nonneg (by norm_num only)
  have hs := pow_le_pow_left₀ hbn hb.le 2
  have hc := Real.one_sub_sq_div_two_le_cos (x := b * u)
  rw [mul_pow] at hc
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg u)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg u))).2
  nlinarith only [hc, hm, sq_nonneg u]

private theorem dual_norm_sq (u : ℝ) :
    let b := Real.log (201 / 100)
    ‖2 * ((4 / 3 : ℂ) - (67 / 100) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I)) /
            (1 - (u : ℂ) * Complex.I)‖ ^
        2 =
      4 * ((4 / 3 : ℝ) ^ 2 + (67 / 100) ^ 2 - 2 * (4 / 3) * (67 / 100) * Real.cos (b * u)) /
        (1 + u ^ 2) := by
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_re,
    Complex.div_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, mul_one, zero_sub,
    sub_zero, add_zero, neg_zero, Real.exp_zero, one_mul, Real.cos_neg, Real.sin_neg]
  norm_num only [Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  congr 1 <;> nlinarith only [Real.sin_sq_add_cos_sq (Real.log (201 / 100) * u)]

/-- The explicit dual Fourier multiplier has norm at most `199 / 150`
at every real frequency, by the quadratic lower estimate for cosine. -/
public theorem dual_multiplier_norm_le (u : ℝ) :
    let b := Real.log (201 / 100)
    ‖2 * ((4 / 3 : ℂ) - (67 / 100) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I)) /
          (1 - (u : ℂ) * Complex.I)‖ ≤
      199 / 150 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num only)).mp
  rw [dual_norm_sq]
  exact dual_sq_le u

private theorem dual_integral_eq (u : ℝ) :
    let a : ℂ := 1 - (u : ℂ) * Complex.I
    let b := Real.log (201 / 100)
    2 *
        ((∫ t in Set.Iic (0 : ℝ), Complex.exp (a * t)) -
          (1 / 3 : ℂ) * (∫ t in (0 : ℝ)..b, Complex.exp (a * t))) =
      2 * ((4 / 3 : ℂ) - (67 / 100) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I)) / a := by
  let a : ℂ := 1 - (u : ℂ) * Complex.I
  let b := Real.log (201 / 100)
  have ha : a.re = 1 := by
    simp only [a, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  have hne : a ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at ha
    exact zero_ne_one ha
  have he :
    Complex.exp (a * (b : ℂ)) = (201 / 100 : ℂ) * Complex.exp (-((b * u : ℝ) : ℂ) * Complex.I) := by
    rw [show a * (b : ℂ) = (b : ℂ) + -((b * u : ℝ) : ℂ) * Complex.I
        by
        rw [Complex.ofReal_mul]
        dsimp only [a]
        ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num only)]
    norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat]
  change
    2 *
        ((∫ t in Set.Iic (0 : ℝ), Complex.exp (a * t)) -
          (1 / 3 : ℂ) * (∫ t in (0 : ℝ)..b, Complex.exp (a * t))) =
      _
  rw [integral_exp_mul_complex_Iic
      (by
        rw [ha]; exact one_pos),
    integral_exp_mul_complex hne, he]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- The two pieces of the rescaled dual weight give a Fourier integral
whose doubled norm is bounded uniformly by `199 / 150`. -/
public theorem dual_integral_norm_le (u : ℝ) :
    let a : ℂ := 1 - (u : ℂ) * Complex.I
    let b := Real.log (201 / 100)
    ‖2 *
          ((∫ t in Set.Iic (0 : ℝ), Complex.exp (a * t)) -
            (1 / 3 : ℂ) * (∫ t in (0 : ℝ)..b, Complex.exp (a * t)))‖ ≤
      199 / 150 := by
  dsimp only
  rw [dual_integral_eq u]
  exact dual_multiplier_norm_le u

/-- The asymmetric penalty on the positive half-line is bounded above by
the truncated dual weight times the transform value. -/
public theorem dual_positive_penalty_le (g t : ℝ) :
    -(max (-g) 0 + max g 0 / 3) * Real.exp t ≤
      (if t ≤ Real.log (201 / 100) then -(Real.exp t / 3) else 0) * g := by
  by_cases ht : t ≤ Real.log (201 / 100)
  · rw [ite_eq_left ht]
    calc
      _ ≤ (-(g / 3)) * Real.exp t :=
        mul_le_mul_of_nonneg_right (by linarith only [le_max_right (-g) 0, le_max_left g 0])
          (Real.exp_pos t).le
      _ = _ := by ring
  · rw [ite_eq_right ht, zero_mul]
    exact
      mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr
          (add_nonneg (le_max_right (-g) 0) (div_nonneg (le_max_right g 0) (by norm_num only))))
        (Real.exp_pos t).le

/-- The weighted penalty on the positive half-line is bounded by the integral
against the negative part of the dual weight on its finite support. -/
public theorem dual_positive_integral_le (g : ℝ → ℝ)
    (hp :
      MeasureTheory.IntegrableOn (fun t ↦ -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp t)
        (Set.Ioi 0))
    (hg :
      MeasureTheory.IntegrableOn (fun t ↦ -(Real.exp t / 3) * g t)
        (Set.Ioc 0 (Real.log (201 / 100)))) :
    (∫ t in Set.Ioi (0 : ℝ), -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp t) ≤
      ∫ t in (0 : ℝ)..Real.log (201 / 100), -(Real.exp t / 3) * g t := by
  let b := Real.log (201 / 100)
  have hb : 0 ≤ b := Real.log_nonneg (by norm_num only)
  have hs : Set.Ioc (0 : ℝ) b ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
  have hμ :
    (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ioc 0 b) =
      MeasureTheory.volume.restrict (Set.Ioc 0 b) := by
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hs]
  rw [intervalIntegral.integral_of_le hb, ← hμ, ←
    MeasureTheory.integral_indicator (s := Set.Ioc (0 : ℝ) b) measurableSet_Ioc]
  apply MeasureTheory.integral_mono_ae hp
  · apply (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
    unfold MeasureTheory.IntegrableOn
    rw [hμ]
    exact hg
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have h := dual_positive_penalty_le (g t) t
  by_cases ht' : t ≤ b
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) b from ⟨ht, ht'⟩)]
    exact h.trans_eq (by rw [ite_eq_left ht'])
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc (0 : ℝ) b from fun hm ↦ ht' hm.2)]
    exact h.trans_eq (by rw [ite_eq_right ht', zero_mul])

/-- An integrable pair of factors admits Fubini after multiplication by the
Fourier phase. Its modulus is one at every real pair. -/
public theorem dual_phase_integrable {F W : ℝ → ℂ} (hF : MeasureTheory.Integrable F)
    (hW : MeasureTheory.Integrable W) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ F p.1 * W p.2 * Complex.exp (-((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have h := hF.mul_prod hW
  have hc : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (-((2 * p.1 * p.2 : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  apply h.norm.mono' (h.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact
    Filter.Eventually.of_forall fun p ↦ by
      simp only [Pi.mul_apply, norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, neg_zero, Real.exp_zero,
        mul_one, le_refl]

/-- For integrable input and dual weight, a uniform bound on the weight's
Fourier transform bounds the pairing by that bound times the input's L¹ norm. -/
public theorem dual_pairing_norm_le {F W : ℝ → ℂ} (hF : MeasureTheory.Integrable F)
    (hW : MeasureTheory.Integrable W) {C : ℝ}
    (hC : ∀ x : ℝ, ‖∫ t : ℝ, W t * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤ C) :
    ‖∫ t : ℝ, W t * ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤
      C * ∫ x : ℝ, ‖F x‖ := by
  have h := dual_phase_integrable hF hW
  have he :=
    MeasureTheory.integral_integral_swap (f := fun x t : ℝ ↦
      F x * W t * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)) h
  have he' :
    (∫ x : ℝ, F x * ∫ t : ℝ, W t * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)) =
      (∫ t : ℝ, W t * ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)) := by
    simp only [← MeasureTheory.integral_const_mul]
    simpa only [mul_assoc, mul_left_comm] using he
  rw [← he']
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · exact hF.norm.const_mul C
  · exact
      Filter.Eventually.of_forall fun x ↦ by
        simp only [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- The rescaled dual weight, supported on the negative half-line and the
interval up to `log (201 / 100)`. -/
public noncomputable def dualWeight (t : ℝ) : ℂ :=
  (Set.Iic (0 : ℝ)).indicator (fun s ↦ (Real.exp s : ℂ)) t -
    (Set.Ioc (0 : ℝ) (Real.log (201 / 100))).indicator (fun s ↦ (1 / 3 : ℂ) * (Real.exp s : ℂ)) t

private theorem dual_weight_integrable : MeasureTheory.Integrable dualWeight := by
  unfold dualWeight
  apply MeasureTheory.Integrable.sub
  · exact
      (MeasureTheory.integrable_indicator_iff measurableSet_Iic).2
        (Complex.ofRealCLM.integrable_comp (integrableOn_exp_Iic (c := 0)))
  · apply (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
    exact ((Complex.continuous_ofReal.comp Real.continuous_exp).const_mul _).integrableOn_Ioc

private theorem dual_weight_transform (x : ℝ) :
    ‖∫ t : ℝ, dualWeight t * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤ 199 / 300 := by
  let b := Real.log (201 / 100)
  let a : ℂ := 1 - ((2 * x : ℝ) : ℂ) * Complex.I
  let P := fun t : ℝ ↦ Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)
  have he (t : ℝ) : (Real.exp t : ℂ) * P t = Complex.exp (a * t) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [P, a]
    rw [Complex.ofReal_mul]
    ring
  let f := fun t : ℝ ↦ Complex.exp (a * t)
  have ha : 0 < a.re := by
    simp only [a, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_lt_one]
  have h₁ :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Iic).2
      (integrableOn_exp_mul_complex_Iic ha 0)
  have hf : Continuous f := by fun_prop
  have h₂ : MeasureTheory.Integrable ((Set.Ioc (0 : ℝ) b).indicator (fun s ↦ (1 / 3 : ℂ) * f s)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (hf.const_mul (1 / 3 : ℂ)).integrableOn_Ioc
  have hEq (t : ℝ) :
    dualWeight t * P t =
      (Set.Iic (0 : ℝ)).indicator f t -
        (Set.Ioc (0 : ℝ) b).indicator (fun s ↦ (1 / 3 : ℂ) * f s) t := by
    unfold dualWeight
    change (_ - (Set.Ioc (0 : ℝ) b).indicator (fun s ↦ (1 / 3 : ℂ) * (Real.exp s : ℂ)) t) * P t = _
    rw [sub_mul]
    congr 1
    · by_cases ht : t ∈ Set.Iic (0 : ℝ)
      · simpa only [Set.indicator_of_mem ht] using he t
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    · by_cases ht : t ∈ Set.Ioc (0 : ℝ) b
      · simp only [Set.indicator_of_mem ht, mul_assoc, he, f]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  change ‖∫ t : ℝ, dualWeight t * P t‖ ≤ _
  simp_rw [hEq]
  rw [MeasureTheory.integral_sub h₁ h₂, MeasureTheory.integral_indicator measurableSet_Iic,
    MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.integral_const_mul, ←
    intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 201 / 100))]
  have h := dual_integral_norm_le (2 * x)
  dsimp only at h
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num only [Complex.norm_ofNat]] at h
  linarith only [h]

/-- Pairing an integrable input with the rescaled weight costs at most
`199 / 300` times the input's L¹ norm. -/
public theorem dual_weight_pairing_le {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) :
    ‖∫ t : ℝ, dualWeight t * ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I)‖ ≤
      (199 / 300 : ℝ) * ∫ x : ℝ, ‖F x‖ :=
  dual_pairing_norm_le hF dual_weight_integrable dual_weight_transform

private theorem dual_weight_real_integral (g : ℝ → ℝ)
    (h₁ : MeasureTheory.IntegrableOn (fun t ↦ Real.exp t * g t) (Set.Iic 0))
    (h₂ :
      MeasureTheory.IntegrableOn (fun t ↦ (Real.exp t / 3) * g t)
        (Set.Ioc 0 (Real.log (201 / 100)))) :
    (∫ t : ℝ, dualWeight t * (g t : ℂ)) =
      ((∫ t in Set.Iic (0 : ℝ), Real.exp t * g t : ℝ) : ℂ) -
        ((∫ t in (0 : ℝ)..Real.log (201 / 100), (Real.exp t / 3) * g t : ℝ) : ℂ) := by
  let b := Real.log (201 / 100)
  let f₁ := fun t ↦ ((Real.exp t * g t : ℝ) : ℂ)
  let f₂ := fun t ↦ (((Real.exp t / 3) * g t : ℝ) : ℂ)
  have hi₁ : MeasureTheory.Integrable ((Set.Iic (0 : ℝ)).indicator f₁) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Iic).2
      (Complex.ofRealCLM.integrable_comp h₁)
  have hi₂ : MeasureTheory.Integrable ((Set.Ioc (0 : ℝ) b).indicator f₂) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (Complex.ofRealCLM.integrable_comp h₂)
  have he (t : ℝ) :
    dualWeight t * (g t : ℂ) =
      (Set.Iic (0 : ℝ)).indicator f₁ t - (Set.Ioc (0 : ℝ) b).indicator f₂ t := by
    unfold dualWeight
    change
      (_ - (Set.Ioc (0 : ℝ) b).indicator (fun s ↦ (1 / 3 : ℂ) * (Real.exp s : ℂ)) t) * (g t : ℂ) = _
    rw [sub_mul]
    congr 1
    · by_cases ht : t ∈ Set.Iic (0 : ℝ)
      · simp only [Set.indicator_of_mem ht, f₁, Complex.ofReal_mul]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    · by_cases ht : t ∈ Set.Ioc (0 : ℝ) b
      · simp only [Set.indicator_of_mem ht, f₂, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat]
        ring
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  simp_rw [he]
  rw [MeasureTheory.integral_sub hi₁ hi₂, MeasureTheory.integral_indicator measurableSet_Iic,
    MeasureTheory.integral_indicator measurableSet_Ioc, ←
    intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 201 / 100))]
  dsimp only [f₁, f₂]
  exact congrArg₂ (· - ·) (integral_ofReal (𝕜 := ℂ)) intervalIntegral.integral_ofReal

/-- The rescaled objective, with an integrable positive-side penalty, is at
most `199 / 300` times the input's L¹ norm when the transform is real-valued. -/
public theorem dual_rescaled_objective_le {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) (g : ℝ → ℝ)
    (hreal : ∀ t : ℝ, (g t : ℂ) = ∫ x : ℝ, F x * Complex.exp (-((2 * x * t : ℝ) : ℂ) * Complex.I))
    (hp :
      MeasureTheory.IntegrableOn (fun t ↦ -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp t)
        (Set.Ioi 0))
    (h₁ : MeasureTheory.IntegrableOn (fun t ↦ Real.exp t * g t) (Set.Iic 0))
    (h₂ :
      MeasureTheory.IntegrableOn (fun t ↦ (Real.exp t / 3) * g t)
        (Set.Ioc 0 (Real.log (201 / 100)))) :
    (∫ t in Set.Iic (0 : ℝ), Real.exp t * g t) +
        (∫ t in Set.Ioi (0 : ℝ), -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp t) ≤
      (199 / 300 : ℝ) * ∫ x : ℝ, ‖F x‖ := by
  have h := dual_weight_pairing_le hF
  simp_rw [← hreal] at h
  rw [dual_weight_real_integral g h₁ h₂, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  have hp' :=
    dual_positive_integral_le g hp
      (by
        convert h₂.neg using 1
        funext t
        exact neg_mul _ _)
  rw [show (fun t : ℝ ↦ -(Real.exp t / 3) * g t) = (fun t ↦ -((Real.exp t / 3) * g t)) from
      funext (fun _ ↦ neg_mul _ _),
    intervalIntegral.integral_neg] at hp'
  have hb := (le_abs_self _).trans h
  linarith only [hp', hb]

private theorem dual_integral_scale_Iic (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Iic (0 : ℝ), f (a * t)) = a⁻¹ * ∫ t in Set.Iic (0 : ℝ), f t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Iic, ←
    MeasureTheory.integral_indicator measurableSet_Iic, ← smul_eq_mul, ←
    abs_of_pos (inv_pos.mpr ha), ← MeasureTheory.Measure.integral_comp_mul_left]
  congr 1
  funext t
  by_cases ht : t ≤ 0
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (mul_nonpos_of_nonneg_of_nonpos ha.le ht)]
  · rw [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (not_le.mpr (mul_pos ha (lt_of_not_ge ht)))]

/-- Scaling both half-line integrands by the same positive frequency factor
scales their combined integral by that factor's reciprocal. -/
public theorem dual_halfline_scale (f g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Iic (0 : ℝ), f (a * t)) + (∫ t in Set.Ioi (0 : ℝ), g (a * t)) =
      a⁻¹ * ((∫ t in Set.Iic (0 : ℝ), f t) + (∫ t in Set.Ioi (0 : ℝ), g t)) := by
  rw [dual_integral_scale_Iic f ha, MeasureTheory.integral_comp_mul_left_Ioi g 0 ha, mul_zero,
    smul_eq_mul, mul_add]

/-- Returning to the Fourier phase with frequency factor `2π` gives the
unnormalized objective bound with constant `199 / 150`. -/
public theorem dual_objective_le {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) (g : ℝ → ℝ)
    (hreal :
      ∀ t : ℝ,
        (g t : ℂ) = ∫ x : ℝ, F x * Complex.exp (-((2 * x * (Real.pi * t) : ℝ) : ℂ) * Complex.I))
    (hp :
      MeasureTheory.IntegrableOn
        (fun t ↦ -(max (-(g (Real.pi⁻¹ * t))) 0 + max (g (Real.pi⁻¹ * t)) 0 / 3) * Real.exp t)
        (Set.Ioi 0))
    (h₁ : MeasureTheory.IntegrableOn (fun t ↦ Real.exp t * g (Real.pi⁻¹ * t)) (Set.Iic 0))
    (h₂ :
      MeasureTheory.IntegrableOn (fun t ↦ (Real.exp t / 3) * g (Real.pi⁻¹ * t))
        (Set.Ioc 0 (Real.log (201 / 100)))) :
    (2 * Real.pi) *
        ((∫ t in Set.Iic (0 : ℝ), Real.exp (Real.pi * t) * g t) +
          (∫ t in Set.Ioi (0 : ℝ), -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp (Real.pi * t))) ≤
      (199 / 150 : ℝ) * ∫ x : ℝ, ‖F x‖ := by
  have hinv (t : ℝ) : Real.pi * (Real.pi⁻¹ * t) = t := by
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  have h :=
    dual_rescaled_objective_le hF (fun t ↦ g (Real.pi⁻¹ * t)) (fun t ↦ by rw [hreal, hinv]) hp h₁ h₂
  have hs :=
    dual_halfline_scale (fun t ↦ Real.exp t * g (Real.pi⁻¹ * t))
      (fun t ↦ -(max (-(g (Real.pi⁻¹ * t))) 0 + max (g (Real.pi⁻¹ * t)) 0 / 3) * Real.exp t)
      Real.pi_pos
  have hback (t : ℝ) : Real.pi⁻¹ * (Real.pi * t) = t := by
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  simp only [hback] at hs
  rw [hs, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ Real.pi_ne_zero, mul_one]
  linarith only [h]

/-- The phase used by the dual objective agrees with the real Fourier transform. -/
public theorem dual_fourier_eq (F : ℝ → ℂ) (t : ℝ) :
    FourierTransform.fourier F t =
      ∫ x : ℝ, F x * Complex.exp (-((2 * x * (Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun x ↦ by
      simp only [smul_eq_mul, mul_comm (F x)]
      rw [← Complex.ofReal_neg]
      rw [show -2 * Real.pi * x * t = -(2 * x * (Real.pi * t)) by ring]

private theorem dual_fourier_local_integrable {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) :
    let g := fun t : ℝ ↦ (FourierTransform.fourier F (Real.pi⁻¹ * t)).re
    MeasureTheory.IntegrableOn (fun t ↦ Real.exp t * g t) (Set.Iic 0) ∧
      MeasureTheory.IntegrableOn (fun t ↦ (Real.exp t / 3) * g t)
        (Set.Ioc 0 (Real.log (201 / 100))) := by
  let g := fun t : ℝ ↦ (FourierTransform.fourier F (Real.pi⁻¹ * t)).re
  have hc : Continuous (FourierTransform.fourier F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF
  have hg : Continuous g := Complex.continuous_re.comp (hc.comp (by fun_prop))
  refine ⟨?_, ((Real.continuous_exp.div_const 3).mul hg).integrableOn_Ioc⟩
  have hi := (integrableOn_exp_Iic 0).const_mul (∫ x : ℝ, ‖F x‖)
  apply hi.mono' (Real.continuous_exp.mul hg).aestronglyMeasurable
  exact
    Filter.Eventually.of_forall fun t ↦ by
      change ‖Real.exp t * g t‖ ≤ (∫ x : ℝ, ‖F x‖) * Real.exp t
      rw [norm_mul, Real.norm_eq_abs (Real.exp t), abs_of_pos (Real.exp_pos t),
        mul_comm _ (Real.exp t)]
      exact
        mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm F _))
          (Real.exp_pos t).le

/-- For an integrable input with real Fourier transform and integrable
weighted absolute transform on the positive half-line, the original
unnormalized objective is bounded by `199 / 150` times the input L¹ norm. -/
public theorem dual_fourier_objective_le {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F)
    (hreal : ∀ t : ℝ, (FourierTransform.fourier F t).im = 0)
    (hp :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ |(FourierTransform.fourier F t).re| * Real.exp (Real.pi * t)) (Set.Ioi 0)) :
    let g := fun t : ℝ ↦ (FourierTransform.fourier F t).re
    (2 * Real.pi) *
        ((∫ t in Set.Iic (0 : ℝ), Real.exp (Real.pi * t) * g t) +
          (∫ t in Set.Ioi (0 : ℝ), -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp (Real.pi * t))) ≤
      (199 / 150 : ℝ) * ∫ x : ℝ, ‖F x‖ := by
  let g := fun t : ℝ ↦ (FourierTransform.fourier F t).re
  let p := fun t : ℝ ↦ -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp (Real.pi * t)
  have hc : Continuous g :=
    Complex.continuous_re.comp
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hF)
  have hpc : Continuous p := by fun_prop
  have hpi : MeasureTheory.IntegrableOn p (Set.Ioi 0) := by
    apply hp.mono' hpc.aestronglyMeasurable
    exact
      Filter.Eventually.of_forall fun t ↦ by
        change ‖p t‖ ≤ |g t| * Real.exp (Real.pi * t)
        have h := Real.exp_pos (Real.pi * t)
        dsimp only [p]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h, abs_neg,
          abs_of_nonneg
            (add_nonneg (le_max_right _ _) (div_nonneg (le_max_right _ _) (by norm_num only)))]
        apply mul_le_mul_of_nonneg_right _ h.le
        by_cases ht : 0 ≤ g t
        · rw [max_eq_right (neg_nonpos.mpr ht), max_eq_left ht, abs_of_nonneg ht]
          linarith only [ht]
        · have ht' := le_of_not_ge ht
          rw [max_eq_left (neg_nonneg.mpr ht'), max_eq_right ht', abs_of_nonpos ht']
          norm_num only [zero_div, add_zero, le_refl]
  have hs :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff p 0 (inv_pos.mpr Real.pi_pos)).2
      (by simpa only [mul_zero] using hpi)
  simp only [p, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at hs
  obtain ⟨h₁, h₂⟩ := dual_fourier_local_integrable hF
  apply dual_objective_le hF g _ hs h₁ h₂
  intro t
  rw [← dual_fourier_eq]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, hreal]

/-- The normalized Fourier objective is at most `199 / 150` for an integrable
input with real transform and integrable weighted positive-side magnitude. -/
public theorem dual_fourier_normalized_le {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F)
    (hreal : ∀ t : ℝ, (FourierTransform.fourier F t).im = 0)
    (hp :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ |(FourierTransform.fourier F t).re| * Real.exp (Real.pi * t)) (Set.Ioi 0)) :
    let g := fun t : ℝ ↦ (FourierTransform.fourier F t).re
    ((2 * Real.pi) *
          ((∫ t in Set.Iic (0 : ℝ), Real.exp (Real.pi * t) * g t) +
            (∫ t in Set.Ioi (0 : ℝ), -(max (-g t) 0 + max (g t) 0 / 3) * Real.exp (Real.pi * t)))) /
        (∫ x : ℝ, ‖F x‖) ≤
      199 / 150 := by
  by_cases hn : (∫ x : ℝ, ‖F x‖) = 0
  · simp only [hn, div_zero]
    norm_num only
  · have hpos := lt_of_le_of_ne (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _) (Ne.symm hn)
    exact (div_le_iff₀ hpos).2 (dual_fourier_objective_le hF hreal hp)

/-- The critical coefficient of the common-kernel model, for a positive
normalized objective bounded by the dual constant. -/
public theorem dual_critical_coefficient_ge {C : ℝ} (hC : 0 < C) (hu : C ≤ 199 / 150) :
    (10000 / 39601 : ℝ) ≤ 4 / (9 * C ^ 2) := by
  have hs := pow_le_pow_left₀ hC.le hu 2
  apply (le_div_iff₀ (mul_pos (by norm_num only) (pow_pos hC 2))).2
  linarith only [hs]

end PseudoPrime.PrimeTestBounds.MillerRabin
