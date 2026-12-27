/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Accuracy from a single rational integral on the fixed line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For X ≥ 10⁹, L ≥ 60 and X ≤ T ≤ XL⁴ with 2¹⁹ L⁴ ≤ X,
the width of the normalized right bracket is at most
1.000002 XL/T. Bound T/(T−1) by a rational number and use the
slack between 1/2¹⁹ and 0.000002 for the endpoint correction. -/
private theorem ray_width_constant {L X T : ℝ} (hl : 60 ≤ L) (hx : 1000000000 ≤ X)
    (he : 524288 * L ^ 4 ≤ X) (ht : X ≤ T) (hu : T ≤ X * L ^ 4) :
    (L + (X ^ 2 * L + 1) / (T - 1)) / X ≤ 1.000002 * X * L / T := by
  have h0 : 0 < X := by linarith only [hx]
  have hj : 524288 * T ≤ X ^ 2 := by linarith only [hu, mul_le_mul_of_nonneg_left he h0.le]
  have hs : 1000000000 ≤ X ^ 2 * L := by
    have hs1 := le_mul_of_one_le_right h0.le (by linarith only [hx] : 1 ≤ X)
    have hs2 := le_mul_of_one_le_right (sq_nonneg X) (by linarith only [hl] : 1 ≤ L)
    linarith only [hx, hs1, hs2]
  have hw : T / (T - 1) ≤ 1.000000002 :=
    (div_le_iff₀ (by linarith only [ht, hx])).mpr (by linarith only [ht, hx])
  have hf := mul_le_mul_of_nonneg_left hw (by linarith only [hs] : 0 ≤ X ^ 2 * L + 1)
  rw [div_le_div_iff₀ h0 (h0.trans_le ht), add_mul, div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hj (by linarith only [hl] : 0 ≤ L), hs, hf]

/-- Throughout √x ≤ T ≤ √x(log x)⁴ with log x ≥ 60 the normalized
width is at most 1.000002 √x log x/T. Substitute X = √x after
checking the growth estimates on the full ray. -/
theorem psi_ray_width_le {x T : ℝ} (hx : Real.exp 60 ≤ x) (ht : Real.sqrt x ≤ T)
    (hu : T ≤ Real.sqrt x * Real.log x ^ 4) :
    psiRayWidth T x ≤ 1.000002 * Real.sqrt x * Real.log x / T := by
  obtain ⟨hl, hg, he⟩ := psi_ray_threshold hx
  have hr := ray_width_constant hl hg he ht hu
  rw [Real.sq_sqrt ((Real.exp_pos _).le.trans hx)] at hr
  exact hr

/-- For x ≥ exp(60), T = √x(log x)⁴ meets the rate threshold for
the fixed line, and its normalized width is at most 1.000002/(log x)³.
Cancel the positive factor √x log x in the general bound. -/
theorem psi_ray_width_small {x : ℝ} (hx : Real.exp 60 ≤ x) :
    2 * (65 / 64) - 1 < psiRayScale x ∧
      psiRayWidth (psiRayScale x) x ≤ 1.000002 / Real.log x ^ 3 := by
  obtain ⟨hl, hg, _⟩ := psi_ray_threshold hx
  have hX : 0 < Real.sqrt x := by linarith only [hg]
  have hp : 0 < Real.log x := by linarith only [hl]
  have ht : Real.sqrt x ≤ psiRayScale x :=
    le_mul_of_one_le_right hX.le (one_le_pow₀ (by linarith only [hl] : 1 ≤ Real.log x))
  refine ⟨by linarith only [hg, ht], (psi_ray_width_le hx ht le_rfl).trans (le_of_eq ?_)⟩
  rw [psiRayScale, div_eq_div_iff (mul_pos hX (pow_pos hp 4)).ne' (pow_pos hp 3).ne']
  ring

/-- At every x ≥ exp(60) the signed normalized Chebyshev error
differs from the single right integral with its centering correction
by at most 0.500001/(log x)³. The integral is on b = 65/64,
independently of x. Apply the half-width bound without RH. -/
theorem psi_ray_center_close {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |(Chebyshev.psi x - x) / Real.sqrt x - psiRayCenter (65 / 64) (psiRayScale x) x| ≤
      0.500001 / Real.log x ^ 3 := by
  have hl := (psi_ray_threshold hx).1
  have h3 : 3 ≤ x := by linarith only [Real.add_one_le_exp 60, hx]
  obtain ⟨hT, hw⟩ := psi_ray_width_small hx
  have hu :=
    psi_ray_center_error h3 (by linarith only [hl]) (by norm_num only : (1 : ℝ) < 65 / 64) hT
  exact hu.trans ((div_le_div_of_nonneg_right hw zero_le_two).trans (le_of_eq (by ring)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
