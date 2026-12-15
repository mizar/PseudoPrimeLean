/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.Ring

/-! # Angular Fourier transforms of autocorrelations and even convolution tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The angular Fourier transform of a real spline, with the `2 * π`
conversion from the Fourier library's frequency. -/
@[expose]
noncomputable def splineAngularFourier (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  FourierTransform.fourier (fun x ↦ (f x : ℂ)) (t / (2 * Real.pi))

/-- In angular coordinates the Fourier phase is `-x * t`. -/
theorem spline_angular_integral (f : ℝ → ℝ) (t : ℝ) :
    splineAngularFourier f t = ∫ x, Complex.exp ((-(x * t) : ℝ) * Complex.I) * (f x : ℂ) := by
  rw [splineAngularFourier, Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,
    show -2 * Real.pi * x * (t / (2 * Real.pi)) = -(x * t) by
      rw [neg_mul, neg_mul, neg_mul, mul_comm (2 * Real.pi) x, mul_assoc,
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]]

/-- Moving the real-space argument by `S` multiplies its angular Fourier
transform by the phase at `S * t`. -/
theorem spline_angular_translate (f : ℝ → ℝ) (S t : ℝ) :
    splineAngularFourier (fun x ↦ f (x + S)) t =
      Complex.exp ((S * t : ℝ) * Complex.I) * splineAngularFourier f t := by
  rw [spline_angular_integral, spline_angular_integral, ← MeasureTheory.integral_const_mul]
  rw [←
    MeasureTheory.integral_add_right_eq_self
      (fun y ↦
        Complex.exp ((S * t : ℝ) * Complex.I) *
          (Complex.exp ((-(y * t) : ℝ) * Complex.I) * (f y : ℂ)))
      S]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show S * t + -((x + S) * t) = -(x * t) by ring]

/-- The Fourier transform of the self-convolution is the square of the
transform of the original spline. Integrability suffices for the convolution
formula, which is used before translating and reflecting the test. -/
theorem spline_angular_self_convolution {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (t : ℝ) :
    splineAngularFourier (fun x ↦ ∫ y, f y * f (x - y)) t = splineAngularFourier f t ^ 2 := by
  have hcomplex : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hf
  have hc := Real.fourier_mul_convolution_eq hcomplex hcomplex (t / (2 * Real.pi))
  change
    FourierTransform.fourier (fun x ↦ ∫ y, (f y : ℂ) * (f (x - y) : ℂ)) (t / (2 * Real.pi)) =
      _ at hc
  simp only [splineAngularFourier, pow_two, ← Complex.ofReal_mul, integral_complex_ofReal] at hc ⊢
  exact hc

/-- At a negative angular frequency the transform of a real spline is
the conjugate of its transform at the opposite frequency. -/
theorem spline_angular_fourier_neg (f : ℝ → ℝ) (t : ℝ) :
    splineAngularFourier f (-t) = (starRingEnd ℂ) (splineAngularFourier f t) := by
  unfold splineAngularFourier
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_conj, map_mul,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [show -2 * Real.pi * x * (-t / (2 * Real.pi)) = -(-2 * Real.pi * x * (t / (2 * Real.pi))) by
      ring,
    Complex.ofReal_neg, neg_mul]

/-- Convolution with the reflected spline gives the autocorrelation
whose Fourier transform is the nonnegative squared magnitude. -/
theorem spline_angular_correlation {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (t : ℝ) :
    splineAngularFourier (fun x ↦ ∫ y, f (-y) * f (x - y)) t =
      (‖splineAngularFourier f t‖ ^ 2 : ℝ) := by
  have hcomplex : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hf
  have hreflect : MeasureTheory.Integrable (fun x ↦ (f (-x) : ℂ)) :=
    (MeasureTheory.Measure.measurePreserving_neg
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrable_comp_of_integrable
      hcomplex
  have hc := Real.fourier_mul_convolution_eq hreflect hcomplex (t / (2 * Real.pi))
  change
    FourierTransform.fourier (fun x ↦ ∫ y, (f (-y) : ℂ) * (f (x - y) : ℂ)) (t / (2 * Real.pi)) =
      _ at hc
  have hn : splineAngularFourier (fun x ↦ f (-x)) t = splineAngularFourier f (-t) := by
    unfold splineAngularFourier
    rw [neg_div, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  change _ = splineAngularFourier (fun x ↦ f (-x)) t * splineAngularFourier f t at hc
  rw [hn, spline_angular_fourier_neg, mul_comm ((starRingEnd ℂ) (splineAngularFourier f t)),
    Complex.mul_conj'] at hc
  simpa only [splineAngularFourier, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_pow] using hc

/-- At real frequencies the signed test is the real part of the
translated square of the spline transform. -/
@[expose]
noncomputable def splineSignedFrequency (f : ℝ → ℝ) (S t : ℝ) : ℝ :=
  (Complex.exp ((S * t : ℝ) * Complex.I) * splineAngularFourier f t ^ 2).re

/-- The even logarithmic test averages the self-convolution at the two
arguments `S + y` and `S - y`. Its prime-power term uses the value at
`y = log m`. -/
@[expose]
noncomputable def splineSignedTest (f : ℝ → ℝ) (S y : ℝ) : ℝ :=
  ((∫ x, f x * f (S + y - x)) + ∫ x, f x * f (S - y - x)) / 2

/-- The signed logarithmic test is even by exchange of its two summands. -/
theorem spline_signed_test_even (f : ℝ → ℝ) (S : ℝ) : Function.Even (splineSignedTest f S) := by
  intro y
  simp only [splineSignedTest, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm]

/-- Multiplication by the angular phase preserves integrability. -/
theorem spline_angular_integrable {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (t : ℝ) :
    MeasureTheory.Integrable (fun x ↦ Complex.exp ((-(x * t) : ℝ) * Complex.I) * (f x : ℂ)) := by
  have he : Continuous (fun x : ℝ ↦ Complex.exp ((-(x * t) : ℝ) * Complex.I)) := by fun_prop
  have hc := Complex.ofRealCLM.integrable_comp hf
  apply hf.norm.mono' (he.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with x
  change ‖Complex.exp ((-(x * t) : ℝ) * Complex.I) * (f x : ℂ)‖ ≤ ‖f x‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- The transform of an even reflection average is the real part of
the original transform. Integrability gives linearity of the integral. -/
private theorem spline_angular_even_average {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g) (t : ℝ) :
    splineAngularFourier (fun y ↦ (g y + g (-y)) / 2) t = ((splineAngularFourier g t).re : ℂ) := by
  have hgneg : MeasureTheory.Integrable (fun y ↦ g (-y)) :=
    (MeasureTheory.Measure.measurePreserving_neg
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrable_comp_of_integrable
      hg
  have hreflect : splineAngularFourier (fun y ↦ g (-y)) t = splineAngularFourier g (-t) := by
    unfold splineAngularFourier
    rw [neg_div, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  calc
    _ = (splineAngularFourier g t + splineAngularFourier (fun y ↦ g (-y)) t) / 2 := by
      simp only [spline_angular_integral, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_ofNat]
      simp only [div_eq_mul_inv, ← mul_assoc, mul_add]
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_add (spline_angular_integrable hg t)
          (spline_angular_integrable hgneg t)]
    _ = _ := by
      rw [hreflect, spline_angular_fourier_neg]
      apply Complex.ext <;>
        simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;>
        ring

/-- The explicit formula's even logarithmic test has exactly the
signed frequency used in the zero-sum comparison. -/
theorem spline_signed_test_fourier {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (S t : ℝ) :
    splineAngularFourier (splineSignedTest f S) t = (splineSignedFrequency f S t : ℂ) := by
  let K (y : ℝ) := ∫ x, f x * f (y - x)
  let g (y : ℝ) := K (y + S)
  have hK : MeasureTheory.Integrable K :=
    hf.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hf
  have hg : MeasureTheory.Integrable g :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume S).integrable_comp_of_integrable
      hK
  have htest : splineSignedTest f S = fun y ↦ (g y + g (-y)) / 2 := by
    funext y
    simp only [splineSignedTest, g, K, add_comm y S, add_comm (-y) S, ← sub_eq_add_neg]
  rw [htest, spline_angular_even_average hg, splineSignedFrequency]
  change ((splineAngularFourier (fun y ↦ K (y + S)) t).re : ℂ) = _
  rw [spline_angular_translate, spline_angular_self_convolution hf]

/-- The real-frequency signed test is dominated in absolute value by
the squared magnitude of the spline transform. The translation phase
has norm one, so no assumption on the phases of the zeros is needed. -/
theorem abs_spline_signed_frequency_le (f : ℝ → ℝ) (S t : ℝ) :
    |splineSignedFrequency f S t| ≤ ‖splineAngularFourier f t‖ ^ 2 := by
  unfold splineSignedFrequency
  exact
    (Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow])

/-- Summing over any summable enumeration of real zeros, with indices
retaining multiplicity, transfers the pointwise domination to the bound
needed when subtracting the zeta zero sum. -/
theorem spline_signed_zero_sum_le {ι : Type*} (γ : ι → ℝ) (f : ℝ → ℝ) (S : ℝ)
    (hm : Summable (fun i ↦ ‖splineAngularFourier f (γ i)‖ ^ 2)) :
    -(∑' i, splineSignedFrequency f S (γ i)) ≤ ∑' i, ‖splineAngularFourier f (γ i)‖ ^ 2 := by
  have hs : Summable (fun i ↦ splineSignedFrequency f S (γ i)) :=
    hm.of_norm_bounded
      (fun i ↦ by simpa only [Real.norm_eq_abs] using abs_spline_signed_frequency_le f S (γ i))
  rw [← tsum_neg]
  exact
    hs.neg.tsum_le_tsum (fun i ↦ (neg_le_abs _).trans (abs_spline_signed_frequency_le f S (γ i))) hm

/-- The two real-space tests satisfy the corresponding comparison of
their angular transforms summed over the same enumerated real zeros. -/
theorem spline_test_zero_sum_le {ι : Type*} (γ : ι → ℝ) {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) (S : ℝ)
    (hm : Summable (fun i ↦ ‖splineAngularFourier f (γ i)‖ ^ 2)) :
    -(∑' i, (splineAngularFourier (splineSignedTest f S) (γ i)).re) ≤
      ∑' i, (splineAngularFourier (fun x ↦ ∫ y, f (-y) * f (x - y)) (γ i)).re := by
  simp only [spline_signed_test_fourier hf, spline_angular_correlation hf, Complex.ofReal_re]
  exact spline_signed_zero_sum_le γ f S hm

/-- Nonnegative zero weights, such as multiplicities divided by the
number of characters being averaged, preserve the test comparison. -/
theorem spline_weighted_test_zero_sum_le {ι : Type*} (γ : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (S : ℝ)
    (hm : Summable (fun i ↦ w i * ‖splineAngularFourier f (γ i)‖ ^ 2)) :
    -(∑' i, w i * (splineAngularFourier (splineSignedTest f S) (γ i)).re) ≤
      ∑' i, w i * (splineAngularFourier (fun x ↦ ∫ y, f (-y) * f (x - y)) (γ i)).re := by
  simp only [spline_signed_test_fourier hf, spline_angular_correlation hf, Complex.ofReal_re]
  have habs (i : ι) :
    |w i * splineSignedFrequency f S (γ i)| ≤ w i * ‖splineAngularFourier f (γ i)‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (abs_spline_signed_frequency_le f S (γ i)) (hw i)
  have hs : Summable (fun i ↦ w i * splineSignedFrequency f S (γ i)) :=
    hm.of_norm_bounded fun i ↦ by simpa only [Real.norm_eq_abs] using habs i
  rw [← tsum_neg]
  exact hs.neg.tsum_le_tsum (fun i ↦ (neg_le_abs _).trans (habs i)) hm

end PseudoPrime.PrimeTestBounds.MillerRabin
