/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSignedPrimitive

/-! # A finite signed explicit formula on logarithmic intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The finite phase sum includes all zeros up to T, counted
with multiplicity in each instantaneous phase. -/
@[expose]
noncomputable def signedPhases (T t : ℝ) : ℝ :=
  ∑ ρ ∈ zerosUpTo T, triangleInstant ρ t

/-- The normalized primitive at logarithmic height t removes the
square-root amplitude and the Jacobian from the finite phase sum. -/
@[expose]
noncomputable def logPrimitive (T t : ℝ) : ℝ :=
  Real.exp (-(3 / 2) * t) * signedPrimitive T (Real.exp t)

/-- The normalized Chebyshev discrepancy at logarithmic height t
uses the moving square root, before comparison with the fixed window. -/
@[expose]
noncomputable def movingError (t : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp t) - Real.exp t) * Real.exp (-(t / 2))

/-- The correction to the moving discrepancy consists of the constant
from the explicit formula and the derivative of the normalizing factor. -/
@[expose]
noncomputable def logCorrection (T t : ℝ) : ℝ :=
  Real.log (2 * Real.pi) * Real.exp (-(t / 2)) - 3 / 2 * logPrimitive T t

/-- Under RH the normalized primitive is continuous on the whole
logarithmic axis, by positivity of the exponential. -/
theorem log_primitive_continuous (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (logPrimitive T) := by
  apply Continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id'))
  exact
    continuous_iff_continuousAt.mpr fun t ↦
      (signed_primitive_continuous hRH hT (Real.exp_pos t)).comp Real.continuous_exp.continuousAt

/-- The exponential factors cancel in the oscillatory term, leaving
only the inverse square root on the arithmetic terms. -/
private theorem log_primitive_scale (t a b : ℝ) :
    Real.exp (-(3 / 2) * t) * ((a + Real.sqrt (Real.exp t) * b) * Real.exp t) =
      a * Real.exp (-(t / 2)) + b := by
  have h : Real.exp (-(3 / 2) * t) * Real.exp t = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add, show -(3 / 2) * t + t = -(t / 2) by ring]
  rw [mul_left_comm, h, add_mul, ← Real.exp_half, mul_right_comm _ b, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

/-- The chain and product rules on a right neighborhood give the
finite signed formula without excluding logarithms of prime powers. -/
theorem log_primitive_right (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    HasDerivWithinAt (logPrimitive T) (movingError t + signedPhases T t + logCorrection T t)
      (Set.Ioi t) t := by
  have he :=
    (signed_primitive_right hRH hT (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t).hasDerivWithinAt
      (show Set.MapsTo Real.exp (Set.Ioi t) (Set.Ici (Real.exp t)) from fun _ hx ↦
        (Real.exp_lt_exp.mpr hx).le)
  have hd := ((hasDerivAt_id' t).const_mul (-(3 / 2))).exp
  have h := hd.hasDerivWithinAt.mul he
  rw [Real.log_exp, log_primitive_scale] at h
  convert h using 1
  · rfl
  · simp only [movingError, signedPhases, logCorrection, logPrimitive, Function.comp_apply]
    ring

/-- The finite phase sum is continuous at every logarithmic argument
by continuity of its individual phases. -/
theorem signed_phases_continuous (T : ℝ) : Continuous (signedPhases T) := by
  exact continuous_finsetSum _ fun ρ _ ↦ triangle_instant_continuous ρ

/-- The correction is continuous under RH for nonnegative cutoffs,
so it can be separated from the signed interval integral. -/
theorem log_correction_continuous (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (logCorrection T) := by
  exact
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id'.div_const (2 : ℝ)).neg)).sub
      (continuous_const.mul (log_primitive_continuous hRH hT))

/-- On any finite logarithmic interval the arithmetic step function
is monotone before the continuous subtraction and rescaling. -/
theorem moving_error_integrable (a b : ℝ) :
    IntervalIntegrable movingError MeasureTheory.volume a b := by
  have hi :=
    (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable (μ := MeasureTheory.volume) (a :=
      a) (b := b)
  exact
    (hi.sub (Real.continuous_exp.intervalIntegrable a b)).mul_continuousOn
      (Real.continuous_exp.comp (continuous_id'.div_const (2 : ℝ)).neg).continuousOn

/-- On any oriented logarithmic interval, the signed discrepancy plus
the finite phases integrates to the primitive difference less the correction.
The right-derivative FTC includes every arithmetic jump. -/
theorem signed_log_integral (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    (∫ t in a..b, movingError t + signedPhases T t) =
      logPrimitive T b - logPrimitive T a - ∫ t in a..b, logCorrection T t := by
  have hi := (moving_error_integrable a b).add ((signed_phases_continuous T).intervalIntegrable a b)
  have hc := (log_correction_continuous hRH hT).intervalIntegrable (μ := MeasureTheory.volume) a b
  apply eq_sub_iff_add_eq.mpr
  rw [← intervalIntegral.integral_add hi hc]
  exact
    intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (log_primitive_continuous hRH hT).continuousOn (fun t _ ↦ log_primitive_right hRH hT t)
      (hi.add hc)

/-- Endpoint and correction bounds control the integral for either
orientation, with two endpoint costs and a length-proportional error. -/
theorem signed_log_bound (hRH : RiemannHypothesis) {T a b V C : ℝ} (hT : 0 ≤ T)
    (hv : ∀ t ∈ Set.uIcc a b, |logPrimitive T t| ≤ V)
    (hc : ∀ t ∈ Set.uIcc a b, |logCorrection T t| ≤ C) :
    |∫ t in a..b, movingError t + signedPhases T t| ≤ 2 * V + C * |b - a| := by
  have hi :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f :=
      logCorrection T)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hc t (Set.uIoc_subset_uIcc ht))
  rw [Real.norm_eq_abs] at hi
  rw [signed_log_integral hRH hT, two_mul]
  exact
    (abs_sub _ _).trans
      (add_le_add
        ((abs_sub _ _).trans (add_le_add (hv b Set.right_mem_uIcc) (hv a Set.left_mem_uIcc))) hi)

/-- On a unit parameter interval of nonzero slope m the Jacobian
divides the endpoint error by |m| and cancels the length in the
correction term. This covers increasing and decreasing windows. -/
theorem signed_unit_bound (hRH : RiemannHypothesis) {T a m V C : ℝ} (hT : 0 ≤ T) (hm : m ≠ 0)
    (hv : ∀ t ∈ Set.uIcc a (a + m), |logPrimitive T t| ≤ V)
    (hc : ∀ t ∈ Set.uIcc a (a + m), |logCorrection T t| ≤ C) :
    |∫ v in (0 : ℝ)..1, movingError (a + m * v) + signedPhases T (a + m * v)| ≤
      2 * V / |m| + C := by
  rw [intervalIntegral.integral_comp_add_mul (fun t ↦ movingError t + signedPhases T t) hm a,
    smul_eq_mul, mul_zero, add_zero, mul_one, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hm)]
  have h := signed_log_bound hRH hT hv hc
  rw [add_sub_cancel_left] at h
  rw [mul_add, mul_div_cancel₀ _ (abs_ne_zero.mpr hm), mul_comm _ C]
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
