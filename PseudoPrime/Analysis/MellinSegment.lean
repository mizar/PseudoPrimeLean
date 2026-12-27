/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinRamp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplication by a finite Mellin segment -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The integral of exp(sy) from y = 0 to y = u on the line s = b+it,
written in closed form for b > 0. Its frequency representation keeps
the horizontal multiplier explicit. -/
noncomputable def mellinSegment (b u t : ℝ) : ℂ :=
  (Complex.exp (linePoint b t * u) - 1) / linePoint b t

/-- The input of the reflected Fourier transform giving the Mellin
segment. The exponential is restricted to (0,u] so the support lies
on the positive ray for u ≥ 0. -/
private noncomputable def segmentWeight (b u : ℝ) : ℝ → ℂ :=
  (Set.Ioc 0 u).indicator (fun y => (Real.exp (b * y) : ℂ))

/-- The segment weight is integrable by continuity of the exponential
on a compact interval, even if the interval happens to be empty. -/
private theorem integrable_segmentWeight (b u : ℝ) :
    MeasureTheory.Integrable (segmentWeight b u) := by
  have hc : Continuous (fun y : ℝ => (Real.exp (b * y) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [segmentWeight, MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
  exact
    (hc.integrableOn_Icc (μ := MeasureTheory.volume) (a := 0) (b := u)).mono_set
      Set.Ioc_subset_Icc_self

/-- At negative y the segment weight vanishes directly from the
indicator. This support fact removes the reflected transform. -/
private theorem segmentWeight_zero (b u : ℝ) {y : ℝ} (hy : y < 0) : segmentWeight b u y = 0 := by
  exact Set.indicator_of_notMem (fun h => hy.not_ge (Set.mem_Ioc.mp h).1.le) _

/-- The phase in the reflected transform combines with the real
exponential to give exp(sy) inside the segment. -/
private theorem segmentWeight_phase (b u t y : ℝ) :
    segmentWeight b u y * angularPhase y (-t) =
      (Set.Ioc 0 u).indicator (fun x => Complex.exp (linePoint b t * x)) y := by
  rw [segmentWeight, ← Set.indicator_mul_left _ _ (fun x => angularPhase x (-t))]
  refine congrArg (fun f : ℝ → ℂ => (Set.Ioc 0 u).indicator f y) ?_
  funext z
  rw [exp_line_eq, angularPhase, angularPhase, mul_neg, mul_neg, mul_comm z t]

/-- At positive b and nonnegative u the closed multiplier is the
reflected Fourier transform of the segment weight. Integrate the
exponential with complex coefficient s on the real segment. -/
private theorem mellinSegment_eq {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (t : ℝ) :
    mellinSegment b u t = angularFourier (segmentWeight b u) (-t) := by
  simp only [angularFourier, segmentWeight_phase,
    MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le hu, integral_exp_mul_complex (linePoint_ne hb t),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mellinSegment]

/-- The Mellin segment preserves integrability of an integrable
kernel by angular Fourier duality with a compactly supported input. -/
theorem integrable_mul_segment {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {f : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) :
    MeasureTheory.Integrable (fun t => f t * mellinSegment b u t) := by
  simp only [mellinSegment_eq hb hu]
  exact integrable_mul_angular_neg hf (integrable_segmentWeight _ _)

/-- Multiplication by the segment preserves vanishing of a Fourier
transform at all nonpositive arguments. Its time input is supported
on the nonnegative ray. -/
theorem angularFourier_segment_zero {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) {f : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) (hF : ∀ z ≤ 0, angularFourier f z = 0) {y : ℝ} (hy : y ≤ 0) :
    angularFourier (fun t => f t * mellinSegment b u t) y = 0 := by
  simp only [mellinSegment_eq hb hu]
  exact
    angularFourier_mul_zero hf (integrable_segmentWeight _ _) hF
      (fun _ hx => segmentWeight_zero _ _ hx) hy

end PseudoPrime.Analysis
