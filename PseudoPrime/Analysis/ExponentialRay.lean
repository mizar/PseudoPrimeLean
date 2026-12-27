/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exponential weights on the two half-lines at a variable center -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The real exponential exp(−r v) on v = d(y−L) > 0, extended by zero
and viewed as a complex function. For d = 1 or −1 this is a one-sided
weight at L with positive decay rate r. Pairing it with a signal will
give the two estimates at a possible jump. -/
noncomputable def expRay (r d L y : ℝ) : ℂ :=
  ((Set.Ioi (0 : ℝ)).indicator (fun v => Real.exp (-r * v)) (d * (y - L)) : ℝ)

/-- If d is a sign, the substitution y = L+dv sends the one-sided
kernel to the positive half-line independently of L. -/
theorem expRay_at {d : ℝ} (hd : d = 1 ∨ d = -1) (r L v : ℝ) :
    expRay r d L (L + d * v) =
      ((Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-r * t)) v : ℝ) := by
  have he : d * (L + d * v - L) = v := by rcases hd with rfl | rfl <;> ring
  rw [expRay, he]

/-- Complex conjugation fixes the ray because it is a real exponential
on its support. This turns an inner product into an ordinary integral. -/
theorem conj_expRay (r d L y : ℝ) : starRingEnd ℂ (expRay r d L y) = expRay r d L y := by
  exact Complex.conj_ofReal _

/-- For a positive rate and either orientation d the ray is integrable.
Translate or reflect the positive half-line exponential integral.
This supplies the L¹ hypothesis of Plancherel. -/
theorem integrable_expRay {r d : ℝ} (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L : ℝ) :
    MeasureTheory.Integrable (expRay r d L) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).integrable_indicator measurableSet_Ioi
  have hk :
    MeasureTheory.Integrable
      (fun y => (Set.Ioi (0 : ℝ)).indicator (fun v => Real.exp (-r * v)) (d * (y - L))) := by
    rcases hd with rfl | rfl
    · simp only [one_mul]
      exact hi.comp_sub_right L
    · simp only [neg_one_mul, neg_sub]
      exact hi.comp_sub_left L
  exact hk.ofReal

/-- The ray has pointwise norm at most one at any positive rate.
Use the sign of its exponent on the active half-line. -/
theorem norm_expRay_le {r : ℝ} (hr : 0 < r) (d L y : ℝ) : ‖expRay r d L y‖ ≤ 1 := by
  unfold expRay
  by_cases hv : 0 < d * (y - L)
  · rw [Set.indicator_of_mem hv, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hv.le
  · rw [Set.indicator_of_notMem hv, Complex.ofReal_zero, norm_zero]
    exact zero_le_one

/-- A positive rate ray in either direction is in L². Its norm squared
is bounded by its integrable norm, uniformly in the center. -/
theorem memLp_expRay {r d : ℝ} (hr : 0 < r) (hd : d = 1 ∨ d = -1) (L : ℝ) :
    MeasureTheory.MemLp (expRay r d L) 2 := by
  have hi := integrable_expRay hr hd L
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply hi.norm.mono' (hi.aestronglyMeasurable.norm.pow 2)
  exact
    Filter.Eventually.of_forall fun y => by
      change ‖‖expRay r d L y‖ ^ 2‖ ≤ ‖expRay r d L y‖
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_expRay_le hr d L y)

/-- For any complex function f the integral is unchanged by the
substitution y = L+dv with d equal to 1 or −1. Use translation and
reflection to put both rays on the same positive half-line. -/
theorem integral_ray_subst (f : ℝ → ℂ) {d : ℝ} (hd : d = 1 ∨ d = -1) (L : ℝ) :
    (∫ y, f y) = ∫ v, f (L + d * v) := by
  rcases hd with rfl | rfl
  · simp only [one_mul, MeasureTheory.integral_add_left_eq_self]
  · simp only [neg_one_mul, ← sub_eq_add_neg, MeasureTheory.integral_sub_left_eq_self]

/-- Pairing the ray with any complex function f can be computed on
(0,∞), with the phase or signal evaluated at L+dv. The indicator cuts
off the other half-line after the affine substitution. -/
theorem integral_mul_expRay (f : ℝ → ℂ) {d : ℝ} (hd : d = 1 ∨ d = -1) (r L : ℝ) :
    (∫ y, f y * expRay r d L y) =
      ∫ v in Set.Ioi (0 : ℝ), f (L + d * v) * (Real.exp (-r * v) : ℂ) := by
  rw [integral_ray_subst _ hd L, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  by_cases hv : v ∈ Set.Ioi (0 : ℝ)
  · simp only [expRay_at hd, Set.indicator_of_mem hv]
  · simp only [expRay_at hd, Set.indicator_of_notMem hv, Complex.ofReal_zero, mul_zero]

end PseudoPrime.Analysis
