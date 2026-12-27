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

/-! # Transferring a signed comparison through exponential weights -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Let T be positive, p = T+d and d a sign. Normalizing the contribution
of X by p leaves exactly X/T after subtracting dX. Cancel T only in
this scalar identity so no denominators enter the comparison integral. -/
private theorem ray_shift_rate {T p d : ℝ} (hT : 0 < T) (hd : d = 1 ∨ d = -1) (he : p = T + d)
    (X : ℝ) : d * X * (1 / T) * p = d * X + X / T := by
  rw [← div_eq_mul_one_div, div_mul_eq_mul_div, div_eq_iff hT.ne', add_mul,
    div_mul_cancel₀ _ hT.ne', he]
  rcases hd with rfl | rfl <;> ring

/-- Suppose p and T are positive, and a pointwise signed comparison
against the rates p, c and T holds for v > 0. If the middle integral
converges, integrate the inequality on the whole positive half-line.
The two outer integrals are explicit reciprocals. -/
private theorem ray_compare_integral {p T c d A F X : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (hT : 0 < T)
    (hi : MeasureTheory.IntegrableOn (fun v => Real.exp (-c * v) * f v) (Set.Ioi 0))
    (h :
      ∀ v : ℝ,
        0 < v →
          d * (F + X) * Real.exp (-p * v) ≤
            d * A * (Real.exp (-c * v) * f v) + d * X * Real.exp (-T * v)) :
    d * (F + X) * (1 / p) ≤
      d * A * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v) * f v) + d * X * (1 / T) := by
  have hl := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).const_mul (d * (F + X))
  have hr := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hT) 0).const_mul (d * X)
  have hm :=
    MeasureTheory.setIntegral_mono_on hl ((hi.const_mul (d * A)).add hr) measurableSet_Ioi
      (fun v hv => h v hv)
  simp only [Pi.add_apply] at hm
  rw [MeasureTheory.integral_add (hi.const_mul (d * A)) hr] at hm
  simpa only [MeasureTheory.integral_const_mul, integral_exp_ray hp, integral_exp_ray hT] using hm

/-- For T,p positive with p = T+d and d = ±1, integrate a signed pointwise
comparison against a constant main term at rate T. The normalized
integral at rate c bounds dF with additive error X/T in both directions.
This is the transfer from monotonicity to the first moment. -/
theorem ray_first_transfer {p T c d A F X : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (hT : 0 < T)
    (hd : d = 1 ∨ d = -1) (he : p = T + d)
    (hi : MeasureTheory.IntegrableOn (fun v => Real.exp (-c * v) * f v) (Set.Ioi 0))
    (h :
      ∀ v : ℝ,
        0 < v →
          d * (F + X) * Real.exp (-p * v) ≤
            d * A * (Real.exp (-c * v) * f v) + d * X * Real.exp (-T * v)) :
    d * F ≤ d * (A * (p * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-c * v) * f v)) + X / T := by
  have hm := mul_le_mul_of_nonneg_right (ray_compare_integral hp hT hi h) hp.le
  rw [add_mul, ray_shift_rate hT hd he X, ← div_eq_mul_one_div, div_mul_cancel₀ _ hp.ne'] at hm
  linarith only [hm]

end PseudoPrime.Analysis
