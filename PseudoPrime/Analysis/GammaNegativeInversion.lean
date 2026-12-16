/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaSubtractedMellin
import PseudoPrime.Analysis.GammaCentralFirstMoment

/-!
# Gamma inversion on the negative strip

The inverse transform includes the subtracted origin residue. This is the exact
constant-conductor contribution needed on a left Mellin line.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- A vertical line of nonzero real part avoids zero. Comparing real parts supplies
the denominator nonvanishing for shifting Gamma by one. -/
theorem verticalPoint_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) : ((c : ℂ) + t * Complex.I) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hr
  exact hc hr

/-- For c < 0, Gamma on the vertical line c is its shifted value divided by c+it.
The recurrence keeps the negative-line inversion attached to its origin subtraction. -/
theorem Gamma_negative_vertical_eq_div {c : ℝ} (hc : c < 0) (t : ℝ) :
    Complex.Gamma ((c : ℂ) + t * Complex.I) =
      Complex.Gamma (((c + 1 : ℝ) : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I) := by
  apply (eq_div_iff (verticalPoint_ne_zero hc.ne t)).mpr
  have hs : (((c + 1 : ℝ) : ℂ) + t * Complex.I) = ((c : ℂ) + t * Complex.I) + 1 := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hs, Complex.Gamma_add_one _ (verticalPoint_ne_zero hc.ne t)]
  ring

/-- The inverse denominator on a negative vertical line has norm at most (-c) inverse.
Use the absolute real part as a uniform norm lower bound. -/
theorem norm_negative_vertical_inv_le {c : ℝ} (hc : c < 0) (t : ℝ) :
    ‖((c : ℂ) + t * Complex.I)⁻¹‖ ≤ (-c)⁻¹ := by
  have hl := Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, abs_of_neg hc] at hl
  rw [norm_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le (neg_pos.mpr hc) hl) (neg_pos.mpr hc)).mpr hl

/-- On a negative line, a linear factor in the norm of the contour variable is
absorbed by shifting Gamma once. The constant term costs at most `a / (-c)`. -/
theorem norm_Gamma_negative_mul_linear_le {c a : ℝ} (hc : c < 0) (ha : 0 ≤ a) (t : ℝ) :
    let u : ℂ := (c : ℂ) + t * Complex.I
    ‖Complex.Gamma u‖ * (a + ‖u‖) ≤
      ‖Complex.Gamma (((c + 1 : ℝ) : ℂ) + t * Complex.I)‖ * (a / (-c) + 1) := by
  dsimp only
  rw [Gamma_negative_vertical_eq_div hc, norm_div, div_mul_eq_mul_div, mul_div_assoc, add_div,
    div_self (norm_ne_zero_iff.mpr (verticalPoint_ne_zero hc.ne t))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_le_add _ le_rfl
  rw [div_eq_mul_inv, div_eq_mul_inv, ← norm_inv]
  exact mul_le_mul_of_nonneg_left (norm_negative_vertical_inv_le hc t) ha

/-- Gamma on -1 < c < 0 is continuous as a shifted positive-line Gamma quotient.
This supplies measurability independently of a contour-shift assertion. -/
theorem continuous_Gamma_negative_vertical {c : ℝ} (hlo : -1 < c) (hhi : c < 0) :
    Continuous (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + t * Complex.I)) := by
  have hp : 0 < c + 1 := by linarith only [hlo]
  have h :=
    (continuous_Gamma_vertical hp).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (verticalPoint_ne_zero hhi.ne)
  exact
    h.congr
      (fun t ↦ by
        simpa only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, mul_comm] using
          (Gamma_negative_vertical_eq_div hhi t).symm)

/-- Gamma is absolutely integrable on every negative vertical line -1 < c < 0.
Bound the reciprocal recurrence factor uniformly and use positive-line integrability. -/
theorem integrable_Gamma_negative_vertical {c : ℝ} (hlo : -1 < c) (hhi : c < 0) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + t * Complex.I)) := by
  have hp : 0 < c + 1 := by linarith only [hlo]
  have hf :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀
      (verticalPoint_ne_zero hhi.ne)
  have h :=
    (integrable_Gamma_vertical hp).bdd_mul hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_negative_vertical_inv_le hhi))
  apply h.congr
  exact
    Filter.Eventually.of_forall
      (fun t ↦ by
        simpa only [Pi.inv_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv, mul_comm] using
          (Gamma_negative_vertical_eq_div hhi t).symm)

/-- On `-1 < c < 0`, the negative-line Gamma norm has a finite first moment
in the contour variable. The positive-line Gamma norm supplies the majorant. -/
theorem integrable_Gamma_negative_mul_linear {c a : ℝ} (hlo : -1 < c) (hc : c < 0) (ha : 0 ≤ a) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ * (a + ‖(c : ℂ) + t * Complex.I‖)) := by
  have hu : Continuous (fun t : ℝ ↦ (c : ℂ) + t * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont :=
    (continuous_Gamma_negative_vertical hlo hc).norm.mul
      ((continuous_const : Continuous (fun _ : ℝ ↦ a)).add hu.norm)
  refine
    ((integrable_Gamma_vertical (by linarith only [hlo] : 0 < c + 1)).norm.mul_const
          (a / (-c) + 1)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg ha (norm_nonneg _)))]
  simpa only [mul_comm Complex.I] using norm_Gamma_negative_mul_linear_le hc ha t

/-- The Gamma norm on `-1 < c < 0` has a finite second moment in the contour
variable. One recurrence reduces it to the first height moment on a positive line. -/
theorem integrable_Gamma_negative_mul_sq {c : ℝ} (hlo : -1 < c) (hc : c < 0) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ * (1 + ‖(c : ℂ) + t * Complex.I‖ ^ 2)) := by
  have hp : 0 < c + 1 := by linarith only [hlo]
  let u (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  let G (t : ℝ) := ‖Complex.Gamma (((c + 1 : ℝ) : ℂ) + Complex.I * t)‖
  have hu : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hG :=
    ((integrable_Gamma_vertical hp).norm.const_mul |c|).add
      (integrable_abs_mul_norm_Gamma_vertical hp)
  have hsq : MeasureTheory.Integrable (fun t : ℝ ↦ ‖Complex.Gamma (u t)‖ * ‖u t‖ ^ 2) := by
    refine
      hG.mono'
        ((continuous_Gamma_negative_vertical hlo hc).norm.mul (hu.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
    change ‖‖Complex.Gamma (u t)‖ * ‖u t‖ ^ 2‖ ≤ |c| * G t + |t| * G t
    have hn : ‖u t‖ ≤ |c| + |t| := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)), pow_two]
    have he : ‖Complex.Gamma (u t)‖ * ‖u t‖ = G t := by
      dsimp only [u, G]
      rw [Gamma_negative_vertical_eq_div hc, norm_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (verticalPoint_ne_zero hc.ne t)), mul_comm (t : ℂ)]
    rw [← mul_assoc, he, ← add_mul]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  exact
    ((integrable_Gamma_negative_vertical hlo hc).norm.add hsq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, u, mul_add, mul_one])

/-- For -1 < c < 0 and u > 0, the inverse Gamma Mellin transform is exp(-u)-1.
Apply actual Mellin inversion to the subtracted density with both convergence inputs.
The minus one is the origin residue, not a discarded absolute-value error. -/
theorem mellinInv_Gamma_negative {c u : ℝ} (hlo : -1 < c) (hhi : c < 0) (hu : 0 < u) :
    mellinInv c Complex.Gamma u = (Real.exp (-u) - 1 : ℝ) := by
  have he :
    ∀ t : ℝ,
      mellin gammaSubtractedDensity ((c : ℂ) + t * Complex.I) =
        Complex.Gamma ((c : ℂ) + t * Complex.I) := by
    intro t
    apply mellin_gammaSubtractedDensity
    · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero] using hlo
    · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero] using hhi
  have hv : Complex.VerticalIntegrable (mellin gammaSubtractedDensity) c := by
    exact
      (integrable_Gamma_negative_vertical hlo hhi).congr
        (Filter.Eventually.of_forall (fun t ↦ (he t).symm))
  have hi :=
    mellinInv_mellin_eq c gammaSubtractedDensity hu
      (mellinConvergent_gammaSubtractedDensity (by simpa only [Complex.ofReal_re] using hlo)
        (by simpa only [Complex.ofReal_re] using hhi))
      hv (continuous_gammaSubtractedDensity.continuousAt)
  apply Eq.trans _ hi
  dsimp only [mellinInv]
  congr 1
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun t ↦ by simp only [he])

end PseudoPrime.Analysis
