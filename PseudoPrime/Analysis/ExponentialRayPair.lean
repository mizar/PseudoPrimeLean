/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRayFourier
public import PseudoPrime.Analysis.AngularPlancherel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One-sided exponential averages as rational Fourier integrals -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a complex frequency function Z, take the real part of the
pairing against the conjugate ray factor and divide by 2π. The
parameters are rate r, direction d and position L. For a transform
of an integrable L² function this defines a one-sided average. -/
noncomputable def rayValue (r d L : ℝ) (Z : ℝ → ℂ) : ℝ :=
  ((2 * Real.pi)⁻¹ • (∫ t, Z t * starRingEnd ℂ (expRayFactor r d L t))).re

/-- If Z is the angular transform of an L¹ and L² function f, the
pairing at every center L and positive rate r is absolutely convergent
for d = ±1. Apply the integrability part of Plancherel to a ray. -/
theorem integrable_ray_pair {f Z : ℝ → ℂ} {r d : ℝ} (hf : MeasureTheory.Integrable f)
    (h₂ : MeasureTheory.MemLp f 2) (he : ∀ t, angularFourier f t = Z t) (hr : 0 < r)
    (hd : d = 1 ∨ d = -1) (L : ℝ) :
    MeasureTheory.Integrable (fun t => Z t * starRingEnd ℂ (expRayFactor r d L t)) := by
  simpa only [he, angularFourier_expRay hr hd] using
    integrable_angular_mul_conj hf h₂ (integrable_expRay hr hd L) (memLp_expRay hr hd L)

/-- Let Z be the transform of an integrable square integrable real
function f viewed in ℂ. With rate r positive, position L and direction
d = ±1 the rational integral is the integral of exp(−r v) f(L+dv) on
v > 0. Use angular Plancherel, then take real parts after substitution. -/
theorem rayValue_eq {f : ℝ → ℝ} {Z : ℝ → ℂ} {r d : ℝ}
    (hf : MeasureTheory.Integrable (fun y => (f y : ℂ)))
    (h₂ : MeasureTheory.MemLp (fun y => (f y : ℂ)) 2)
    (he : ∀ t, angularFourier (fun y => (f y : ℂ)) t = Z t) (hr : 0 < r) (hd : d = 1 ∨ d = -1)
    (L : ℝ) : rayValue r d L Z = ∫ v in Set.Ioi (0 : ℝ), Real.exp (-r * v) * f (L + d * v) := by
  have h := integral_angular_mul_conj hf h₂ (integrable_expRay hr hd L) (memLp_expRay hr hd L)
  simp only [he, angularFourier_expRay hr hd, conj_expRay] at h
  rw [rayValue, h, inv_smul_smul₀ (mul_pos zero_lt_two Real.pi_pos).ne',
    integral_mul_expRay (fun y => (f y : ℂ)) hd r L]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, mul_comm (f _)]

/-- For integrable real f, translating and possibly reflecting the
variable preserves integrability. This is used on the half-line with
an additional decaying exponential. -/
theorem integrable_ray_shift {f : ℝ → ℝ} {d : ℝ} (hf : MeasureTheory.Integrable f)
    (hd : d = 1 ∨ d = -1) (L : ℝ) : MeasureTheory.Integrable (fun v => f (L + d * v)) := by
  rcases hd with rfl | rfl
  · simpa only [one_mul] using hf.comp_add_left L
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.comp_sub_left L

/-- A one-sided integral of f against a positive rate exponential
converges for either direction whenever f is integrable on ℝ. Bound
the weight by one on v > 0, preserving integrability of the signal. -/
theorem integrableOn_ray {f : ℝ → ℝ} {r d : ℝ} (hf : MeasureTheory.Integrable f) (hr : 0 < r)
    (hd : d = 1 ∨ d = -1) (L : ℝ) :
    MeasureTheory.IntegrableOn (fun v => Real.exp (-r * v) * f (L + d * v)) (Set.Ioi (0 : ℝ)) := by
  have hi := integrable_ray_shift hf hd L
  have hw : Continuous (fun v => Real.exp (-r * v)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  apply
    MeasureTheory.Integrable.mono hi.integrableOn
      (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable.restrict)
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
  have hl :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Set.mem_Ioi.mp hv).le)
  simpa only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using
    mul_le_of_le_one_left (norm_nonneg (f (L + d * v))) hl

end PseudoPrime.Analysis
