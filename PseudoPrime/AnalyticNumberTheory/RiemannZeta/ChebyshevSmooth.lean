/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two one-sided averages of the Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For real `b` this is the complex-valued extension by zero of the
damped error in logarithmic coordinates. It is the time-domain input
to the smoothing theorem. -/
noncomputable def psiSignal (b y : ℝ) : ℂ :=
  psiProfile b y

/-- The smooth nonnegative weight of mass one centered at zero,
viewed as complex-valued for the Fourier transform. Its support has
radius `w.rOut`. -/
noncomputable def psiWeight (w : ContDiffBump (0 : ℝ)) (y : ℝ) : ℂ :=
  w.normed MeasureTheory.volume y

/-- For a real frequency `t`, multiply the regularized zeta factor at
height `2πt` by the Fourier transform of a smooth weight. This frequency
function contains no summation over primes or zeros. -/
noncomputable def psiSpectrum (b : ℝ) (w : ContDiffBump (0 : ℝ)) (t : ℝ) : ℂ :=
  FourierTransform.fourier (psiWeight w) t * psiTransform (b + (2 * Real.pi * t : ℝ) * Complex.I)

/-- Convolve the damped signal with the smooth weight at logarithmic
position `L`. We evaluate this at both ends of a short interval to
bound either sign of the error. -/
noncomputable def psiSmoothed (b : ℝ) (w : ContDiffBump (0 : ℝ)) : ℝ → ℂ :=
  MeasureTheory.convolution (psiWeight w) (psiSignal b) (ContinuousLinearMap.mul ℂ ℂ)

/-- Under RH, extending the damped error by zero gives an integrable
signal for every `b > 1/2`. The single endpoint does not affect the
positive-half-line integral. -/
theorem psiSignal_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b) :
    MeasureTheory.Integrable (psiSignal b) := by
  have h : MeasureTheory.IntegrableOn (psiDamped b) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact psiDamped_integrable hRH hb
  exact (h.integrable_indicator measurableSet_Ici).ofReal

/-- At a real position, combine the Fourier character and the cutoff.
This pointwise identity converts the whole-line transform into the
positive-half-line transform with height `2πt`. -/
private theorem psiSignal_phase (b t y : ℝ) :
    Complex.exp ((-2 * Real.pi * y * t : ℝ) * Complex.I) • psiSignal b y =
      (Set.Ici (0 : ℝ)).indicator
        (fun v ↦ (psiDamped b v : ℂ) * Complex.exp ((-(2 * Real.pi * t * v) : ℝ) * Complex.I))
        y := by
  by_cases hy : 0 ≤ y
  · rw [psiSignal, psiProfile, Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul,
      mul_comm, show -2 * Real.pi * y * t = -(2 * Real.pi * t * y) by ring]
  · rw [psiSignal, psiProfile, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
      Complex.ofReal_zero, smul_zero]

/-- For all frequencies on a vertical line `b > 1/2` under RH, the
Fourier transform of the signal is the regularized zeta factor.
Use the phase identity and the half-line Mellin calculation. -/
theorem psiSignal_fourier (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b) (t : ℝ) :
    FourierTransform.fourier (psiSignal b) t =
      psiTransform (b + (2 * Real.pi * t : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [psiSignal_phase, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact (psi_damped_fourier hRH hb _).2

/-- The weight has compact support. Composition with the real embedding
preserves that support, which will give continuity of the convolution. -/
theorem psiWeight_support (w : ContDiffBump (0 : ℝ)) : HasCompactSupport (psiWeight w) := by
  exact (w.hasCompactSupport_normed (μ := MeasureTheory.volume)).comp_left Complex.ofReal_zero

/-- The complex weight is continuous by continuity of its normalized real
part. Together with compact support this gives absolute integrability. -/
theorem psiWeight_continuous (w : ContDiffBump (0 : ℝ)) : Continuous (psiWeight w) := by
  exact Complex.continuous_ofReal.comp w.continuous_normed

/-- Every normalized weight is integrable, as needed for the Fourier
convolution theorem. Use its compact support and continuity. -/
theorem psiWeight_integrable (w : ContDiffBump (0 : ℝ)) :
    MeasureTheory.Integrable (psiWeight w) := by
  exact (psiWeight_continuous w).integrable_of_hasCompactSupport (psiWeight_support w)

/-- The Fourier transform of the weight is absolutely integrable.
Compact support and smoothness give a Schwartz function whose transform
is again Schwartz. No numerical decay estimate on the weight is needed. -/
theorem psiWeight_fourier_integrable (w : ContDiffBump (0 : ℝ)) :
    MeasureTheory.Integrable (FourierTransform.fourier (psiWeight w)) := by
  let f := (psiWeight_support w).toSchwartzMap (Complex.ofRealCLM.contDiff.comp w.contDiff_normed)
  exact (FourierTransform.fourier f).integrable

/-- For an integrable complex signal, its Fourier transform is continuous.
Use the standard real Fourier character and the real inner product.
This supplies the measurability needed for the product estimate. -/
private theorem psi_fourier_continuous {f : ℝ → ℂ} (hi : MeasureTheory.Integrable f) :
    Continuous (FourierTransform.fourier f) := by
  exact
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi

/-- Under RH at `b > 1/2`, the frequency function is the Fourier transform
of the smoothed signal. Apply Fourier multiplication to both integrable
factors and use the half-line formula on the second factor. -/
theorem psiSmoothed_fourier (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : FourierTransform.fourier (psiSmoothed b w) = psiSpectrum b w := by
  funext t
  rw [psiSmoothed,
    Real.fourier_mul_convolution_eq (psiWeight_integrable w) (psiSignal_integrable hRH hb),
    psiSignal_fourier hRH hb, psiSpectrum]

/-- Under RH on every line `b > 1/2`, the spectrum is integrable.
The Fourier transform of the signal is bounded by its integral norm,
and the transform of the weight is integrable. This justifies inversion. -/
theorem psiSpectrum_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : MeasureTheory.Integrable (psiSpectrum b w) := by
  have hm :=
    (psi_fourier_continuous (psiSignal_integrable hRH hb)).aestronglyMeasurable (μ :=
      MeasureTheory.volume)
  have h :=
    (psiWeight_fourier_integrable w).mul_bdd hm
      (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm (psiSignal b)))
  simp only [psiSignal_fourier hRH hb] at h
  exact h

/-- Under RH at `b > 1/2`, the smoothed signal is continuous at every
position, even if the original signal jumps there. Use compact support
of the first factor with local integrability of the second. -/
theorem psiSmoothed_continuous (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : Continuous (psiSmoothed b w) := by
  exact
    (psiWeight_support w).continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ)
      (psiWeight_continuous w) (psiSignal_integrable hRH hb).locallyIntegrable

/-- Fourier inversion holds pointwise on the smoothed signal for
every real position and `b > 1/2` under RH. The minus sign is the
inverse Fourier convention used in the correlation estimate. -/
theorem psiSmoothed_eq_transform (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (y : ℝ) :
    psiSmoothed b w y = FourierTransform.fourier (psiSpectrum b w) (-y) := by
  have hi : MeasureTheory.Integrable (psiSmoothed b w) :=
    (psiWeight_integrable w).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (psiSignal_integrable hRH hb)
  rw [← Real.fourierInv_eq_fourier_neg, ← psiSmoothed_fourier hRH hb]
  refine (hi.fourierInv_fourier_eq ?_ (psiSmoothed_continuous hRH hb w).continuousAt).symm
  rw [psiSmoothed_fourier hRH hb]
  exact psiSpectrum_integrable hRH hb w

/-- For `b > 1/2` under RH the absolute value of the smoothed error at
any position is at most the mass root at each stage. Invert the
spectrum and use the general Fourier bound. -/
theorem psiSmoothed_le_root (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (j : ℕ) (y : ℝ) :
    ‖psiSmoothed b w y‖ ≤ psiMassRoot (psiSpectrum b w) j := by
  rw [psiSmoothed_eq_transform hRH hb]
  exact fourier_le_psiMassRoot (psiSpectrum_integrable hRH hb w) j (-y)

/-- For real `b,y`, the real part of the smoothed signal is the integral
of the real product. Unfold convolution and pull out the real embedding.
The equality uses the convention for the integral of a nonintegrable function. -/
theorem psiSmoothed_re (b : ℝ) (w : ContDiffBump (0 : ℝ)) (y : ℝ) :
    (psiSmoothed b w y).re = ∫ t : ℝ, w.normed MeasureTheory.volume t * psiProfile b (y - t) := by
  rw [psiSmoothed, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply', psiWeight, psiSignal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_re]

/-- Under RH the real integrand of a shifted average is integrable
for `b > 1/2`. The weight is compactly supported and the damped error
is integrable on the whole line. -/
private theorem psi_weight_product (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (y : ℝ) :
    MeasureTheory.Integrable (fun t ↦ w.normed MeasureTheory.volume t * psiProfile b (y - t)) := by
  have h :=
    (psiWeight_support w).convolutionExists_left (ContinuousLinearMap.mul ℂ ℂ)
      (psiWeight_continuous w) (psiSignal_integrable hRH hb).locallyIntegrable y
  change MeasureTheory.Integrable (fun t ↦ psiWeight w t * psiSignal b (y - t)) at h
  simpa only [psiWeight, psiSignal, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re] using h.re

/-- If the weight is nonzero at `t`, then the displacement is less
than its outer radius. This converts pointwise estimates on an open
interval to estimates of the weighted integrand. -/
private theorem psi_weight_mem {w : ContDiffBump (0 : ℝ)} {t : ℝ}
    (ht : w.normed MeasureTheory.volume t ≠ 0) : |t| < w.rOut := by
  have h : t ∈ Function.support (w.normed MeasureTheory.volume) := ht
  rw [w.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
  exact h

/-- For a real multiplier `c`, a lower bound `D` on the signed profile
in the window is also a lower bound on its average under RH for `b > 1/2`.
Use positivity on the support and integral one of the normalized weight. -/
private theorem psi_weight_lower (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) {y D c : ℝ}
    (h : ∀ t : ℝ, |t| < w.rOut → D ≤ c * psiProfile b (y - t)) :
    D ≤ c * (psiSmoothed b w y).re := by
  have hp :
    ∀ t : ℝ,
      w.normed MeasureTheory.volume t * D ≤
        c * (w.normed MeasureTheory.volume t * psiProfile b (y - t)) := by
    intro t
    by_cases hz : w.normed MeasureTheory.volume t = 0
    · rw [hz, zero_mul, zero_mul, mul_zero]
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (h t (psi_weight_mem hz)) (w.nonneg_normed t)
  have hh :=
    MeasureTheory.integral_mono (w.integrable_normed.mul_const D)
      ((psi_weight_product hRH hb w y).const_mul c) hp
  rw [MeasureTheory.integral_mul_const, w.integral_normed, one_mul,
    MeasureTheory.integral_const_mul, ← psiSmoothed_re] at hh
  exact hh

/-- A local bound on a signed multiple of the damped profile yields
a bound by the same absolute multiplier times any mass root.
The estimate is uniform in the center of the averaging interval. -/
theorem psi_local_le_root (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (j : ℕ) {y D c : ℝ}
    (h : ∀ t : ℝ, |t| < w.rOut → D ≤ c * psiProfile b (y - t)) :
    D ≤ |c| * psiMassRoot (psiSpectrum b w) j := by
  refine (psi_weight_lower hRH hb w h).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact
    mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (psiSmoothed_le_root hRH hb w j y))
      (abs_nonneg c)

/-- For `x ≥ 2` and `0 < r ≤ x`, the interval reflected in `log x`
starts at a nonnegative position. The corresponding arguments are at
least `x - r` since multiplying by `x + r` gives at least `x²`. -/
private theorem psi_log_reflection {x r u : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (hrx : r ≤ x)
    (hu : Real.log x + Real.log x - Real.log (x + r) ≤ u) : 0 ≤ u ∧ x - r ≤ Real.exp u := by
  have hx0 : 0 < x := by linarith only [hx]
  have hp := add_pos hx0 hr
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hu)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hx0, Real.exp_log hp] at he
  refine ⟨Real.exp_le_exp.mp ?_, (mul_le_mul_iff_of_pos_right hp).mp ?_⟩
  · rw [Real.exp_zero]
    apply (mul_le_mul_iff_of_pos_right hp).mp
    linarith only [hrx, he, mul_le_mul_of_nonneg_right hx hx0.le]
  · nlinarith only [he, sq_nonneg r]

/-- When the signed error is nonnegative, the interval to the right
of `log x` gives the same lower bound, diminished by at most `r`.
Monotonicity of psi includes every jump at a prime power. -/
private theorem psi_on_right {x r u : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (hp : x ≤ Chebyshev.psi x)
    (hu : Real.log x ≤ u) (hv : u ≤ Real.log (x + r)) :
    0 ≤ u ∧ |Chebyshev.psi x - x| - r ≤ 1 * (Chebyshev.psi (Real.exp u) - Real.exp u) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hx1
  have ha := Real.exp_le_exp.mpr hu
  have hd := Real.exp_le_exp.mpr hv
  rw [Real.exp_log hx0] at ha
  rw [Real.exp_log (add_pos hx0 hr)] at hd
  refine ⟨(Real.log_nonneg hx1).trans hu, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  linarith only [hd, Chebyshev.psi_mono ha]

/-- For a nonpositive signed error use the reflected interval to the
left. Its lower endpoint lies above `x - r` in the original variable.
The monotonicity argument now compares the negatives of the errors. -/
private theorem psi_on_left {x r u : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (hrx : r ≤ x)
    (hp : Chebyshev.psi x ≤ x) (hu : Real.log x + Real.log x - Real.log (x + r) ≤ u)
    (hv : u ≤ Real.log x) :
    0 ≤ u ∧ |Chebyshev.psi x - x| - r ≤ (-1) * (Chebyshev.psi (Real.exp u) - Real.exp u) := by
  obtain ⟨hz, hd⟩ := psi_log_reflection hx hr hrx hu
  have ha := Real.exp_le_exp.mpr hv
  rw [Real.exp_log (by linarith only [hx] : 0 < x)] at ha
  refine ⟨hz, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hp)]
  linarith only [hd, Chebyshev.psi_mono ha]

/-- The sign of the error selects a center `y` and a multiplier of
absolute value one. Every sample within the given radius then controls
the same error at `x`. The two cases use the right and left intervals. -/
private theorem psi_choose_side {x r d : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (hrx : r ≤ x)
    (hd : 2 * d = Real.log (x + r) - Real.log x) :
    ∃ y c : ℝ,
      |c| = 1 ∧
        ∀ t : ℝ,
          |t| < d →
            y - t ≤ Real.log (x + r) ∧
              0 ≤ y - t ∧
              |Chebyshev.psi x - x| - r ≤
                c * (Chebyshev.psi (Real.exp (y - t)) - Real.exp (y - t)) := by
  rcases le_total x (Chebyshev.psi x) with hp | hp
  · refine ⟨Real.log x + d, 1, abs_one, fun t ht ↦ ?_⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp ht
    have hh : Real.log x + d - t ≤ Real.log (x + r) := by linarith only [hd, hl]
    exact ⟨hh, psi_on_right hx hr hp (by linarith only [hu]) hh⟩
  · refine ⟨Real.log x - d, -1, by rw [abs_neg, abs_one], fun t ht ↦ ?_⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp ht
    exact
      ⟨by linarith only [hd, hl, hu],
        psi_on_left hx hr hrx hp (by linarith only [hd, hu]) (by linarith only [hl])⟩

/-- A nonnegative lower bound on a signed error at position `u`
remains valid for the damped profile multiplied by the damping factor
at the upper endpoint `U`. This accounts for the factor in the final bound. -/
private theorem psi_remove_damping {D b u U c : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : u ≤ U) (h : D ≤ c * (Chebyshev.psi (Real.exp u) - Real.exp u)) :
    D ≤ c * Real.exp (b * U) * psiProfile b u := by
  have h0 : 1 ≤ Real.exp (b * U + -(b * u)) := by
    rw [← sub_eq_add_neg, ← mul_sub]
    exact Real.one_le_exp (mul_nonneg hb (sub_nonneg.mpr hv))
  refine (le_mul_of_one_le_right hD h0).trans ?_
  rw [psiProfile, Set.indicator_of_mem hu, psiDamped, Real.exp_add]
  exact
    (mul_le_mul_of_nonneg_right h (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq
      (by ring)

/-- For real `x ≥ 2`, window size `0 < r ≤ x`, `b > 1/2` and RH,
the absolute psi error is at most `r + (x+r)^b · root`. The outer radius is half the difference of
the two logarithms. The sign chooses the side of the jump to average. -/
theorem psi_error_le_window (hRH : RiemannHypothesis) {b x r : ℝ} (hb : 1 / 2 < b) (hx : 2 ≤ x)
    (hr : 0 < r) (hrx : r ≤ x) (w : ContDiffBump (0 : ℝ))
    (hw : 2 * w.rOut = Real.log (x + r) - Real.log x) (j : ℕ) :
    |Chebyshev.psi x - x| ≤ r + (x + r) ^ b * psiMassRoot (psiSpectrum b w) j := by
  have hp : 0 < x + r := by linarith only [hx, hr]
  rw [add_comm, ← sub_le_iff_le_add, Real.rpow_def_of_pos hp, mul_comm (Real.log _) b]
  rcases le_total (|Chebyshev.psi x - x| - r) 0 with hD | hD
  · exact hD.trans (mul_nonneg (Real.exp_pos _).le (psiMassRoot_nonneg _ _))
  obtain ⟨y, c, hc, h⟩ := psi_choose_side hx hr hrx hw
  have hlocal :=
    psi_local_le_root hRH hb w j (y := y) (c := c * Real.exp (b * Real.log (x + r))) (D :=
      |Chebyshev.psi x - x| - r)
      (fun t ht ↦
        psi_remove_damping hD ((half_pos zero_lt_one).trans hb).le (h t ht).2.1 (h t ht).1
          (h t ht).2.2)
  rw [abs_mul, hc, one_mul, abs_of_pos (Real.exp_pos _)] at hlocal
  exact hlocal

/-- Fix an interval length `r` at `x > 0`. The outer radius in the log
coordinate is half the logarithmic ratio. The inner radius is half the
outer radius. This choice removes all auxiliary profiles from applications. -/
noncomputable def psiLogWindow {x r : ℝ} (hx : 0 < x) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  let d := (Real.log (x + r) - Real.log x) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr (Real.log_lt_log hx (lt_add_of_pos_right x hr)))
  ⟨d / 2, d, half_pos hd, half_lt_self hd⟩

/-- Under RH for `x ≥ 2`, `0 < r ≤ x` and `b > 1/2`, every mass
root of the explicit smooth spectrum gives the absolute error bound
`r + (x+r)^b · root`. The radius identity follows by cancellation of two. -/
theorem psi_error_le_root (hRH : RiemannHypothesis) {b x r : ℝ} (hb : 1 / 2 < b) (hx : 2 ≤ x)
    (hr : 0 < r) (hrx : r ≤ x) (j : ℕ) :
    |Chebyshev.psi x - x| ≤
      r +
        (x + r) ^ b *
          psiMassRoot (psiSpectrum b (psiLogWindow (by linarith only [hx] : 0 < x) hr)) j := by
  apply psi_error_le_window hRH hb hx hr hrx
  dsimp only [psiLogWindow]
  ring

/-- The Fourier transform of a real signal at a negative frequency
equals its conjugate at the positive frequency. Conjugating the
integral directly supplies the symmetry used by autocorrelation. -/
private theorem psi_fourier_neg (f : ℝ → ℝ) (t : ℝ) :
    FourierTransform.fourier (fun y ↦ (f y : ℂ)) (-t) =
      starRingEnd ℂ (FourierTransform.fourier (fun y ↦ (f y : ℂ)) t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ←
    integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, mul_neg, Complex.ofReal_neg, neg_mul]

/-- On `b > 1/2` the smooth spectrum is conjugate symmetric under RH.
Both factors are transforms of real functions. Thus its convolution
square is a shift integral of the unmodified spectrum. -/
theorem psiSpectrum_neg (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (t : ℝ) :
    psiSpectrum b w (-t) = starRingEnd ℂ (psiSpectrum b w t) := by
  rw [psiSpectrum, psiSpectrum, ← psiSignal_fourier hRH hb, ← psiSignal_fourier hRH hb, map_mul]
  exact
    congrArg₂ (· * ·) (psi_fourier_neg (w.normed MeasureTheory.volume) t)
      (psi_fourier_neg (psiProfile b) t)

/-- For a real position `x`, positive length `r`, and parameter `c`,
use the line `b = 1/2 + c/log(x+r)`. The power of `x+r` on this
line reduces to a square root and an exponential independent of the height. -/
noncomputable def psiSmoothLine (x r c : ℝ) : ℝ :=
  1 / 2 + c / Real.log (x + r)

/-- For `x ≥ 2` and positive `r,c`, the chosen line is strictly
to the right of one half. This verifies the convergence condition
in the Fourier argument without computing any zeros. -/
theorem psiSmoothLine_gt {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (hc : 0 < c) :
    1 / 2 < psiSmoothLine x r c := by
  exact lt_add_of_pos_right _ (div_pos hc (Real.log_pos (by linarith only [hx, hr])))

/-- At `x ≥ 2` and `r > 0`, the power on the chosen line equals
`exp c * sqrt (x+r)`. Expand the real power at a positive base and
cancel its logarithm. -/
theorem psiSmoothLine_pow {x r : ℝ} (hx : 2 ≤ x) (hr : 0 < r) (c : ℝ) :
    (x + r) ^ psiSmoothLine x r c = Real.exp c * Real.sqrt (x + r) := by
  have hp : 1 < x + r := by linarith only [hx, hr]
  rw [psiSmoothLine, Real.rpow_add (zero_lt_one.trans hp), ← Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_comm (Real.log _) _,
    div_mul_cancel₀ _ (Real.log_pos hp).ne', mul_comm]

/-- For `x > 0` and `r > 0` define the spectrum used in the pointwise
test with parameter `c`. The positive arguments determine both logarithmic
radii, and the formula on the line uses only the regularized zeta function. -/
noncomputable def psiSmoothTest {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (c : ℝ) : ℝ → ℂ :=
  psiSpectrum (psiSmoothLine x r c) (psiLogWindow hx hr)

/-- For `x ≥ 2`, positive `c`, and `0 < r ≤ x`, RH bounds the error
by `r + exp c * sqrt (x+r) * root` at every correlation stage.
Substitution of the line removes the varying power of `x+r`. -/
theorem psi_error_smooth (hRH : RiemannHypothesis) {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hrx : r ≤ x) (hc : 0 < c) (j : ℕ) :
    |Chebyshev.psi x - x| ≤
      r +
        Real.exp c * Real.sqrt (x + r) *
          psiMassRoot (psiSmoothTest (by linarith only [hx] : 0 < x) hr c) j := by
  have h := psi_error_le_root hRH (psiSmoothLine_gt hx hr hc) hx hr hrx j
  rw [psiSmoothLine_pow hx hr] at h
  exact h

/-- The total absolute autocorrelation of the smooth spectrum, using
the convention that the inner integral is evaluated before its norm.
The two integrals use real frequency and real shift, with no zero sum. -/
noncomputable def psiSmoothMass {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (c : ℝ) : ℝ :=
  let G := psiSmoothTest hx hr c
  ∫ v : ℝ, ‖∫ t : ℝ, G (t + v) * starRingEnd ℂ (G t)‖

/-- For `x ≥ 2`, `r,c > 0` under RH, the first mass of the chosen
spectrum is its total absolute autocorrelation. Apply conjugate
symmetry before taking the outer norm. -/
theorem psiSmoothMass_eq (hRH : RiemannHypothesis) {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hc : 0 < c) :
    psiSmoothMass (by linarith only [hx] : 0 < x) hr c =
      psiMass (psiSmoothTest (by linarith only [hx] : 0 < x) hr c) 1 := by
  have h :=
    psiSpectrum_neg hRH (psiSmoothLine_gt hx hr hc)
      (psiLogWindow (by linarith only [hx] : 0 < x) hr)
  unfold psiSmoothMass psiMass psiSmoothTest
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  exact congrArg (fun z : ℂ ↦ ‖z‖) (psiConvolution_correlation h 0 v).symm

/-- Under RH the bound `r + exp c * sqrt (x+r) * sqrt (autocorrelation)`
holds at every real `x ≥ 2` for `0 < r ≤ x` and `c > 0`. Use stage one
in the mass-root inequality and identify its shift integral. -/
theorem psi_error_correlation (hRH : RiemannHypothesis) {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hrx : r ≤ x) (hc : 0 < c) :
    |Chebyshev.psi x - x| ≤
      r +
        Real.exp c * Real.sqrt (x + r) *
          Real.sqrt (psiSmoothMass (by linarith only [hx] : 0 < x) hr c) := by
  rw [psiSmoothMass_eq hRH hx hr hc, ← psiMassRoot_first]
  exact psi_error_smooth hRH hx hr hrx hc 1

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
