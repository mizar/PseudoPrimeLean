/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayReverse
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A continuous interval of scales for the Chebyshev ray estimates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At every real x ≥ exp(60), log x ≥ 60 and √x dominates both
10⁹ and 2¹⁹(log x)⁴. Apply the tangent estimate to the logarithm
of the argument. These bounds apply uniformly to all allowed T. -/
theorem psi_ray_threshold {x : ℝ} (hx : Real.exp 60 ≤ x) :
    60 ≤ Real.log x ∧ 1000000000 ≤ Real.sqrt x ∧ 524288 * Real.log x ^ 4 ≤ Real.sqrt x := by
  have hp := (Real.exp_pos _).trans_le hx
  have hl := (Real.le_log_iff_exp_le hp).mpr hx
  have he := ray_exp_lower hl
  rw [Real.exp_half, Real.exp_log hp] at he
  have hg := pow_le_pow_left₀ (by norm_num only) hl 4
  exact ⟨hl, by linarith only [he, hg], he⟩

/-- For x ≥ exp(60) and √x ≤ T ≤ √x(log x)⁴ the reverse error is
at most 1.414216 √x log x/T. Identify the square of √x before using
the rational comparison at L = log x. -/
theorem psi_ray_slack_le {x T : ℝ} (hx : Real.exp 60 ≤ x) (ht : Real.sqrt x ≤ T)
    (hu : T ≤ Real.sqrt x * Real.log x ^ 4) :
    psiRaySlack T x ≤ 1.414216 * Real.sqrt x * Real.log x / T := by
  obtain ⟨hl, hg, he⟩ := psi_ray_threshold hx
  have hr := ray_constant hl hg he ht hu
  rw [Real.sq_sqrt ((Real.exp_pos _).le.trans hx)] at hr
  exact hr

/-- For x ≥ exp(60), b > 1, T > 2b−1 and √x ≤ T ≤ √x(log x)⁴,
the signed maximum is at least the normalized error minus √x/T,
is at most the root of the larger second moment, and that root
is at most the normalized error plus 1.414216 √x log x/T.
Combine both pointwise estimates. No zero hypothesis is used. -/
theorem psi_ray_range {x b T : ℝ} (hx : Real.exp 60 ≤ x) (hb : 1 < b) (hT : 2 * b - 1 < T)
    (ht : Real.sqrt x ≤ T) (hu : T ≤ Real.sqrt x * Real.log x ^ 4) :
    |Chebyshev.psi x - x| / Real.sqrt x - Real.sqrt x / T ≤ psiRayMax b T x ∧
      psiRayMax b T x ≤ psiRayRoot b T x ∧
      psiRayRoot b T x ≤
        |Chebyshev.psi x - x| / Real.sqrt x + 1.414216 * Real.sqrt x * Real.log x / T := by
  obtain ⟨hl, hg, _⟩ := psi_ray_threshold hx
  have h3 : 3 ≤ x := by linarith only [Real.add_one_le_exp 60, hx]
  have hr :=
    psi_ray_root_le (by linarith only [h3] : 1 ≤ x) (by linarith only [hl]) hb hT
      (by linarith only [hg, ht])
  exact
    ⟨sub_le_iff_le_add.mpr (psi_le_ray_max hb hT h3), psi_ray_max_le_root hb hT x,
      hr.trans (add_le_add_right (psi_ray_slack_le hx ht hu) _)⟩

/-- The fixed scale at x is √x(log x)⁴. It is the largest parameter
in the continuous interval and gives a reverse error of size
1.414216/(log x)³. Only scalar powers enter this definition. -/
noncomputable def psiRayScale (x : ℝ) : ℝ :=
  Real.sqrt x * Real.log x ^ 4

/-- For x ≥ exp(60) the left deficit is at most (log x)⁻⁴ and the
right excess at most 1.414216/(log x)³ on the fixed line b = 65/64.
Set T = √x(log x)⁴ and cancel the positive powers. This unconditional
comparison transfers any divergent candidate rate in both directions. -/
theorem psi_ray_close {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x - 1 / Real.log x ^ 4 ≤
        psiRayMax (65 / 64) (psiRayScale x) x ∧
      psiRayMax (65 / 64) (psiRayScale x) x ≤ psiRayRoot (65 / 64) (psiRayScale x) x ∧
      psiRayRoot (65 / 64) (psiRayScale x) x ≤
        |Chebyshev.psi x - x| / Real.sqrt x + 1.414216 / Real.log x ^ 3 := by
  obtain ⟨hl, hg, _⟩ := psi_ray_threshold hx
  have hX : 0 < Real.sqrt x := by linarith only [hg]
  have hp : 0 < Real.log x := by linarith only [hl]
  have ht : Real.sqrt x ≤ psiRayScale x :=
    le_mul_of_one_le_right hX.le (one_le_pow₀ (by linarith only [hl] : 1 ≤ Real.log x))
  have hT : 2 * (65 / 64) - 1 < psiRayScale x := by linarith only [hg, ht]
  have hm := psi_ray_range hx (by norm_num only : (1 : ℝ) < 65 / 64) hT ht le_rfl
  have he : Real.sqrt x / psiRayScale x = 1 / Real.log x ^ 4 := by
    rw [psiRayScale, ← div_div, div_self hX.ne']
  have hh : 1.414216 * Real.sqrt x * Real.log x / psiRayScale x = 1.414216 / Real.log x ^ 3 := by
    rw [psiRayScale, div_eq_div_iff (mul_pos hX (pow_pos hp 4)).ne' (pow_pos hp 3).ne']
    ring
  rw [he, hh] at hm
  exact hm

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
