/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialRayMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integrating a right-ray increment bound -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For p > 2 and p = T+1 the normalization of a difference
of two rates yields a+2B/(p−2), and the main term x contributes
x+x/T. Clear only the two denominators before using this identity
in the half-line comparison. -/
private theorem ray_right_scalar {p T : ℝ} (hp : 2 < p) (he : p = T + 1) (a B x : ℝ) :
    ((a - B) * (1 / p) + B * (1 / (p - 2)) - x * (1 / T)) * p =
      a + 2 * B / (T - 1) - x - x / T := by
  have ht : 0 < T := by linarith only [hp, he]
  have h0 : 0 < p := by linarith only [hp]
  have hm : 0 < T - 1 := by linarith only [hp, he]
  have h1 : B * (1 / (p - 2)) * p = B + 2 * B / (T - 1) := by
    rw [← div_eq_mul_one_div, div_mul_eq_mul_div, show p - 2 = T - 1 by linarith only [he],
      div_eq_iff hm.ne', add_mul, div_mul_cancel₀ _ hm.ne', he]
    ring
  have h2 : x * (1 / T) * p = x + x / T := by
    rw [← div_eq_mul_one_div, div_mul_eq_mul_div, div_eq_iff ht.ne', add_mul,
      div_mul_cancel₀ _ ht.ne', he]
    ring
  rw [sub_mul, add_mul, h1, h2, ← div_eq_mul_one_div, div_mul_cancel₀ _ h0.ne']
  ring

/-- Suppose p = T+1 > 2 and an integrable g satisfies a pointwise
upper bound by a constant and one exponential increment after
restoring the main term. Integrating with the three indicated rates
gives the exact contribution 2B/(T−1) and the correction x/T.
No sign hypothesis on the coefficient a−B is needed. -/
theorem ray_right_integral {p T W a B x : ℝ} {g : ℝ → ℝ} (hp : 2 < p) (he : p = T + 1)
    (hi : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (h :
      ∀ v : ℝ,
        0 < v →
          W * g v + x * Real.exp (-T * v) ≤
            (a - B) * Real.exp (-p * v) + B * Real.exp (-(p - 2) * v)) :
    W * (p * ∫ v in Set.Ioi (0 : ℝ), g v) + x / T ≤ a + 2 * B / (T - 1) - x := by
  have ht : 0 < T := by linarith only [hp, he]
  have h0 : 0 < p := by linarith only [hp]
  have hm := sub_pos.mpr hp
  have hT := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0).const_mul x
  have ha := (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).const_mul (a - B)
  have hb := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0).const_mul B
  have hu :=
    MeasureTheory.setIntegral_mono_on ((hi.const_mul W).add hT) (ha.add hb) measurableSet_Ioi
      (fun v hv => h v hv)
  simp only [Pi.add_apply] at hu
  rw [MeasureTheory.integral_add (hi.const_mul W) hT, MeasureTheory.integral_add ha hb] at hu
  simp only [MeasureTheory.integral_const_mul, integral_exp_ray h0, integral_exp_ray hm,
    integral_exp_ray ht] at hu
  have hv := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hu) h0.le
  rw [ray_right_scalar hp he] at hv
  linarith only [hv]

end PseudoPrime.Analysis
