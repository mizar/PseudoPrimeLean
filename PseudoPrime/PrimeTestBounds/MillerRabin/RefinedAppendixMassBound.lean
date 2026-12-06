/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixCosine
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation

/-! # Absolute mass estimates for the reflected Appendix A test -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The absolute mass of the reflected test is bounded by the negative and
positive cell masses and the mass of the subtracted exponential. -/
theorem refined_reflected_mass_le {S N P : ℝ} (hS : 53 ≤ S)
    (hcontrols : refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hNeg : (∫ u in 155 / 10 ^ 8 - 13 / 2..(0 : ℝ), |refinedAppendixRemainder u|) ≤ N)
    (hPos : (∫ u in (0 : ℝ)..(50 + 155 / 10 ^ 8), |refinedAppendixEnvelope u|) ≤ P) :
    (∫ x in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8), |refinedAppendixRemainder (S - x)|) ≤
      N + P + 2 * |refinedAppendixJump| := by
  let e : ℝ := 155/10^8
  let r : ℝ := 50+e
  let f (u : ℝ) := |refinedAppendixRemainder u|
  let p (u : ℝ) := |refinedSplineTranslatedKernel e u|
  let q (u : ℝ) := |refinedAppendixJump| * Real.exp (-u/2)
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hR₀ : 0 ≤ r := by dsimp only [r,e]; positivity
  have hrS : r ≤ S := by dsimp only [r,e]; linarith only [hS]
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder hcontrols).abs
  have hp : Continuous p := by
    unfold p refinedSplineTranslatedKernel
    exact (continuous_refined_self_convolution.comp (continuous_id.sub continuous_const)).abs
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hP : (∫ u in (0 : ℝ)..S, p u) ≤
      P := by
    have hzero : (∫ u in r..S, p u) = 0 := by
      calc
        _ = ∫ _ in r..S, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hrS
          intro u hu
          have hx : 50 ≤ u-e := by dsimp only [r] at hu; linarith only [hu.1]
          change |refinedSplineTranslatedKernel e u| = _
          rw [refined_spline_translated_kernel_zero (Or.inr hx), abs_zero]
        _ = _ := intervalIntegral.integral_zero
    rw [← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable 0 r)
      (hp.intervalIntegrable r S), hzero, add_zero]
    have h := hPos
    have heq : (∫ u in (0 : ℝ)..r, p u) = ∫ u in (0 : ℝ)..r, |refinedAppendixEnvelope u| := by
      apply intervalIntegral.integral_congr_Ioo_of_le hR₀
      intro u hu
      simp only [p, e, refinedAppendixEnvelope, refined_spline_clip_kernel_eq hu.1.le]
    rwa [heq]
  have hQ : (∫ u in (0 : ℝ)..S, q u) ≤ 2 * |refinedAppendixJump| := by
    have hD (u : ℝ) :
        HasDerivAt (fun v ↦ -2 * Real.exp (-v/2)) (Real.exp (-u/2)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ -v/2) (-1/2) u :=
        ((hasDerivAt_id' u).neg).div_const 2
      convert hlin.exp.const_mul (-2) using 1
      ring
    have hC : Continuous (fun v : ℝ ↦ Real.exp (-v/2)) := by fun_prop
    dsimp only [q]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hD u) (hC.intervalIntegrable 0 S), neg_zero, zero_div, Real.exp_zero, mul_one]
    have hle : -2 * Real.exp (-S/2) - -2 ≤ 2 := by linarith only [Real.exp_pos (-S/2)]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg refinedAppendixJump)).trans_eq (mul_comm _ _)
  have hpos : (∫ u in (0 : ℝ)..S, f u) ≤
      (P) + 2 * |refinedAppendixJump| := by
    apply le_trans _ (add_le_add hP hQ)
    rw [← intervalIntegral.integral_add (hp.intervalIntegrable 0 S) (hq.intervalIntegrable 0 S)]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hS₀ (hf.intervalIntegrable 0 S)
      ((hp.add hq).intervalIntegrable 0 S)
    intro u hu
    dsimp only [f,p,q]
    rw [refinedAppendixRemainder, ite_eq_left hu.1.le, refinedAppendixEnvelope,
      refined_spline_clip_kernel_eq hu.1.le]
    have h := abs_add_le (refinedSplineTranslatedKernel e u)
      (-(refinedAppendixJump * Real.exp (-u/2)))
    simpa only [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
      Pi.add_apply] using h
  change (∫ x in (0 : ℝ)..S+13/2-e, f (S-x)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left f S, sub_zero,
    show S-(S+13/2-e) = e-13/2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (e-13/2) 0)
      (hf.intervalIntegrable 0 S), add_assoc]
  exact add_le_add hNeg hpos

/-- The same mass bound controls the absolute value of the cosine integral,
since the cosine factor has absolute value at most one. -/
theorem refined_reflected_cos_abs_le {S M : ℝ} (hS : 53 ≤ S)
    (hcontrols : refinedSplineControls 66559 =
      (63133706173457548083536370178480405, 63135521918439741270570670135080546,
        63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hMass : (∫ x in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
      |refinedAppendixRemainder (S - x)|) ≤ M) (t : ℝ) :
    |∫ x in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
      refinedAppendixRemainder (S - x) * Real.cos (x * t)| ≤ M := by
  let r : ℝ := S + 13 / 2 - 155 / 10 ^ 8
  let f (x : ℝ) := refinedAppendixRemainder (S - x)
  let c (x : ℝ) := Real.cos (x * t)
  have hr : 0 ≤ r := by dsimp only [r]; linarith only [hS]
  have hf : Continuous f :=
    (continuous_refined_appendix_remainder hcontrols).comp (continuous_const.sub continuous_id)
  have hc : Continuous c := by unfold c; fun_prop
  change |∫ x in (0 : ℝ)..r, f x * c x| ≤ M
  apply (intervalIntegral.abs_integral_le_integral_abs hr).trans
  apply LE.le.trans _ hMass
  apply intervalIntegral.integral_mono_on hr
    ((hf.mul hc).abs.intervalIntegrable 0 r) (hf.abs.intervalIntegrable 0 r)
  intro x _
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end PseudoPrime.PrimeTestBounds.MillerRabin
