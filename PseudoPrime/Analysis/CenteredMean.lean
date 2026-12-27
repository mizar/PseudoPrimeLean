/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Centered averages of locally integrable complex functions -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The centered integral of a complex function at t divided by the width
2r. The translation identity holds for every r. Bounds on this average
will use positive r and local interval integrability of f. -/
noncomputable def centeredMean (r : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * r)⁻¹ • ∫ u in t - r..t + r, f u

/-- A locally interval integrable complex function has continuous centered
averages at every real radius. Subtract two continuous primitives.
This allows the use of the estimates for continuous amplitudes. -/
theorem continuous_centeredMean {f : ℝ → ℂ}
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b) (r : ℝ) :
    Continuous (centeredMean r f) := by
  have hc := intervalIntegral.continuous_primitive hf 0
  have h :=
    (hc.comp (continuous_id.add (continuous_const (y := r)))).sub
      (hc.comp (continuous_id.sub (continuous_const (y := r))))
  have hh :
    Continuous
      (fun t : ℝ => (2 * r)⁻¹ • ((∫ u in (0 : ℝ)..t + r, f u) - ∫ u in (0 : ℝ)..t - r, f u)) :=
    (continuous_const (y := (2 * r)⁻¹)).smul h
  unfold centeredMean
  simpa only [intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)] using hh

/-- For a continuous complex function A, the two differences of its
integrals across a translated rectangle coincide. Subtract four values
of one primitive. This is the exchange step for moving averages. -/
private theorem rectangle_diff {A : ℝ → ℂ} (hA : Continuous A) (p q d e : ℝ) :
    (∫ t in p..q, A (t + e) - A (t + d)) = ∫ s in d..e, A (q + s) - A (p + s) := by
  have hi := fun a b => hA.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hr : ∀ c : ℝ, IntervalIntegrable (fun t => A (t + c)) MeasureTheory.volume p q := fun c =>
    (hA.comp (continuous_id.add continuous_const)).intervalIntegrable p q
  have hl : ∀ c : ℝ, IntervalIntegrable (fun t => A (c + t)) MeasureTheory.volume d e := fun c =>
    (hA.comp (continuous_const.add continuous_id)).intervalIntegrable d e
  rw [intervalIntegral.integral_sub (hr e) (hr d), intervalIntegral.integral_sub (hl q) (hl p)]
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_add_left]
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 (q + e)) (hi 0 (p + e)), ←
    intervalIntegral.integral_interval_sub_left (hi 0 (q + d)) (hi 0 (p + d)), sub_sub_sub_comm,
    intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
    intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)]

/-- Given local interval integrability of f, integration of the centered
average on [p,q] equals the average of the integrals on [p+s,q+s].
Use the difference identity with the continuous primitive of f.
No support or endpoint regularity assumption is needed. -/
theorem integral_centeredMean {f : ℝ → ℂ}
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b) (p q r : ℝ) :
    (∫ t in p..q, centeredMean r f t) = (2 * r)⁻¹ • ∫ s in (-r)..r, ∫ u in p + s..q + s, f u := by
  simp only [centeredMean, intervalIntegral.integral_smul]
  have h := rectangle_diff (intervalIntegral.continuous_primitive hf 0) p q (-r) r
  simp only [intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _), ← sub_eq_add_neg] at h
  exact congrArg ((2 * r)⁻¹ • ·) h

end PseudoPrime.Analysis
