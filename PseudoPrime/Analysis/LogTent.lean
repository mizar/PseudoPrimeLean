/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Triangular tests on the logarithmic axis -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The tent of height h on [0,2h] in the logarithmic coordinate.
Its expression as a second difference of positive parts is chosen
to match three translated Mellin kernels. -/
noncomputable def logTent (h y : ℝ) : ℝ :=
  max (2 * h - y) 0 - max (h - y) 0 - (max (h - y) 0 - max (-y) 0)

/-- The tent vanishes on the nonpositive half-line when h ≥ 0.
All three positive parts are then linear. -/
theorem logTent_left {h y : ℝ} (hh : 0 ≤ h) (hy : y ≤ 0) : logTent h y = 0 := by
  rw [logTent, max_eq_left (by linarith only [hh, hy] : 0 ≤ 2 * h - y),
    max_eq_left (by linarith only [hh, hy] : 0 ≤ h - y), max_eq_left (neg_nonneg.mpr hy)]
  ring

/-- The tent vanishes on and after its upper endpoint 2h.
Each of the three positive parts is zero. -/
theorem logTent_right {h y : ℝ} (hh : 0 ≤ h) (hy : 2 * h ≤ y) : logTent h y = 0 := by
  rw [logTent, max_eq_right (sub_nonpos.mpr hy),
    max_eq_right (by linarith only [hh, hy] : h - y ≤ 0),
    max_eq_right (by linarith only [hh, hy] : -y ≤ 0)]
  ring

/-- Nonzero tent values use strictly interior arguments. In the
application the corresponding prime-power endpoints are excluded. -/
theorem logTent_mem {h y : ℝ} (hh : 0 ≤ h) (hy : logTent h y ≠ 0) : 0 < y ∧ y < 2 * h := by
  exact
    ⟨lt_of_not_ge (fun h0 => hy (logTent_left hh h0)),
      lt_of_not_ge (fun h2 => hy (logTent_right hh h2))⟩

/-- The decreasing ramp a - y on (0,a] and zero elsewhere.
A difference of two such ramps gives the tent. -/
private noncomputable def finiteRamp (a : ℝ) : ℝ → ℝ :=
  (Set.Ioc 0 a).indicator (fun y => a - y)

/-- On the positive ray, the truncated ramp agrees with a
one-sided linear function by splitting at the right endpoint. -/
private theorem finiteRamp_pos {y : ℝ} (hy : 0 < y) (a : ℝ) : finiteRamp a y = max (a - y) 0 := by
  rcases le_or_gt y a with he | he
  · rw [finiteRamp, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hy, he⟩),
      max_eq_left (sub_nonneg.mpr he)]
  · rw [finiteRamp, Set.indicator_of_notMem (fun h => he.not_ge (Set.mem_Ioc.mp h).2),
      max_eq_right (sub_nonpos.mpr he.le)]

/-- The expression by truncated ramps is convenient for integration.
For nonpositive y both sides vanish, and for positive y the left
ramp in the second difference is zero. -/
private theorem logTent_eq {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    logTent h y = finiteRamp (2 * h) y - 2 * finiteRamp h y := by
  rcases le_or_gt y 0 with he | he
  · have h0 (a : ℝ) : finiteRamp a y = 0 :=
      Set.indicator_of_notMem (fun h => he.not_gt (Set.mem_Ioc.mp h).1) _
    rw [logTent_left hh he, h0, h0, mul_zero, sub_zero]
  · rw [logTent, finiteRamp_pos he, finiteRamp_pos he, max_eq_right (neg_nonpos.mpr he.le)]
    ring

/-- Multiplying the truncated ramp by a continuous function gives
an integrable function by restriction to a compact interval. -/
private theorem integrable_finiteRamp_mul {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    MeasureTheory.Integrable (fun y => finiteRamp a y * f y) := by
  have hc : Continuous (fun y : ℝ => (a - y) * f y) := (continuous_const.sub continuous_id).mul hf
  simp only [finiteRamp, ← Set.indicator_mul_left,
    MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
  exact
    (hc.integrableOn_Icc (μ := MeasureTheory.volume) (a := 0) (b := a)).mono_set
      Set.Ioc_subset_Icc_self

/-- Multiplication by a continuous function preserves integrability
of the tent, by the representation with truncated ramps. -/
theorem integrable_logTent_mul {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : Continuous f) :
    MeasureTheory.Integrable (fun y => logTent h y * f y) := by
  simp only [logTent_eq hh, sub_mul, mul_assoc]
  exact (integrable_finiteRamp_mul hf _).sub ((integrable_finiteRamp_mul hf _).const_mul _)

/-- Reduce the weighted tent integral to two elementary integrals.
Expand the truncated ramps and integrate on their defining intervals. -/
private theorem integral_logTent_mul {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y : ℝ, logTent h y * f y) =
      (∫ y in (0 : ℝ)..2 * h, (2 * h - y) * f y) - 2 * ∫ y in (0 : ℝ)..h, (h - y) * f y := by
  simp only [logTent_eq hh, sub_mul (finiteRamp _ _), mul_assoc (2 : ℝ)]
  rw [MeasureTheory.integral_sub (integrable_finiteRamp_mul hf _)
      ((integrable_finiteRamp_mul hf _).const_mul _),
    MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (mul_nonneg zero_le_two hh),
    intervalIntegral.integral_of_le hh]
  simp only [finiteRamp, ← Set.indicator_mul_left,
    MeasureTheory.integral_indicator measurableSet_Ioc]

/-- A descending ramp over [0,a] has integral a²/2. Integrate
the constant and identity functions separately. -/
private theorem integral_ramp (a : ℝ) : (∫ y in (0 : ℝ)..a, a - y) = a ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => a) (g := fun y : ℝ => y)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

/-- The integral of the tent of height h ≥ 0 is exactly h².
Use the two ramp integrals in the difference formula. -/
theorem integral_logTent {h : ℝ} (hh : 0 ≤ h) : (∫ y : ℝ, logTent h y) = h ^ 2 := by
  have he := integral_logTent_mul hh (continuous_const (y := (1 : ℝ)))
  simp only [mul_one, integral_ramp] at he
  rw [he]
  ring

/-- An explicit antiderivative for the descending ramp weighted
by the exponential follows from the product rule. -/
private theorem ramp_exp_derivative (a y : ℝ) :
    HasDerivAt (fun z => (a + 1 - z) * Real.exp z) ((a - y) * Real.exp y) y := by
  have he := ((hasDerivAt_id' y).const_sub (a + 1)).fun_mul (Real.hasDerivAt_exp y)
  rw [show (a - y) * Real.exp y = -1 * Real.exp y + (a + 1 - y) * Real.exp y from by ring]
  exact he

/-- A descending ramp integrated against exp on [0,a] contributes
exp(a) - (a + 1). Use the derivative of the explicit primitive. -/
private theorem integral_ramp_exp (a : ℝ) :
    (∫ y in (0 : ℝ)..a, (a - y) * Real.exp y) = Real.exp a - (a + 1) := by
  have hc : Continuous (fun y => (a - y) * Real.exp y) :=
    (continuous_const.sub continuous_id).mul Real.continuous_exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ramp_exp_derivative a y)
      (hc.intervalIntegrable _ _),
    Real.exp_zero]
  ring

/-- The exponential moment of a tent of height h ≥ 0 is
(exp(h) - 1)². This is the deterministic centering term for the
exact test on an interval containing no interior integers. -/
theorem integral_logTent_exp {h : ℝ} (hh : 0 ≤ h) :
    (∫ y : ℝ, logTent h y * Real.exp y) = (Real.exp h - 1) ^ 2 := by
  rw [integral_logTent_mul hh Real.continuous_exp, integral_ramp_exp, integral_ramp_exp, two_mul h,
    Real.exp_add]
  ring

/-- Integrate an affine function of the exponential against the
tent using its two explicit moments. The arbitrary real coefficients
will encode an arithmetic value and a main term. -/
theorem integral_logTent_affine {h : ℝ} (hh : 0 ≤ h) (A B : ℝ) :
    (∫ y : ℝ, (A - B * Real.exp y) * logTent h y) = A * h ^ 2 - B * (Real.exp h - 1) ^ 2 := by
  have ht := integrable_logTent_mul hh (continuous_const (y := (1 : ℝ)))
  simp only [mul_one] at ht
  have he (y : ℝ) :
    (A - B * Real.exp y) * logTent h y = A * logTent h y - B * (logTent h y * Real.exp y) := by ring
  simp only [he,
    MeasureTheory.integral_sub (ht.const_mul A)
        ((integrable_logTent_mul hh Real.continuous_exp).const_mul B),
    MeasureTheory.integral_const_mul, integral_logTent hh, integral_logTent_exp hh]

end PseudoPrime.Analysis
