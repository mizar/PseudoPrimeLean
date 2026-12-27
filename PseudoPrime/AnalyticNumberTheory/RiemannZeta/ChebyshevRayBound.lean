/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pointwise Chebyshev bounds from a fixed vertical line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a vertical line b, scale T and real argument x, take the
maximum of zero, the right first moment and the negative left one.
It controls the normalized error up to an additive √x/T and uses
only two absolutely convergent integrals when b > 1 and T > 2b−1. -/
noncomputable def psiRayMax (b T x : ℝ) : ℝ :=
  max 0 (max (psiRayFirst b T x 1) (-psiRayFirst b T x (-1)))

/-- For a vertical line b, scale T and real argument x, take the square
root of the larger of the two second moments. It bounds the signed
maximum by Cauchy-Schwarz and uses one fixed covariance function. -/
noncomputable def psiRayRoot (b T x : ℝ) : ℝ :=
  Real.sqrt (max (psiRaySecond b T x 1) (psiRaySecond b T x (-1)))

/-- For b > 1, T > 2b−1 and every real x ≥ 3, the normalized absolute
Chebyshev error is bounded by the maximum of the signed first moments
and zero, plus √x/T. Apply the one-sided comparison with each sign. -/
theorem psi_le_ray_max {b T x : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (hx : 3 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiRayMax b T x + Real.sqrt x / T := by
  have hp := psi_ray_first_bound hb hT hx (d := 1) (Or.inl rfl)
  have hm := psi_ray_first_bound hb hT hx (d := -1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hp hm
  have he := abs_div (Chebyshev.psi x - x) (Real.sqrt x)
  rw [abs_of_nonneg (Real.sqrt_nonneg x)] at he
  rw [← he, abs_le, psiRayMax]
  constructor
  · have hn :=
      (le_max_right (psiRayFirst b T x 1) (-psiRayFirst b T x (-1))).trans (le_max_right 0 _)
    linarith only [hm, hn]
  · exact hp.trans (add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _)

/-- For b > 1 and T > 2b−1, the signed maximum is at most the square
root of the maximum of the second moments at every real x. Apply
the two square bounds before extracting the root. -/
theorem psi_ray_max_le_root {b T : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (x : ℝ) :
    psiRayMax b T x ≤ psiRayRoot b T x := by
  have hp := psi_ray_sq_le_second hb hT (d := 1) (Or.inl rfl) x
  have hm := psi_ray_sq_le_second hb hT (d := -1) (Or.inr rfl) x
  refine max_le (Real.sqrt_nonneg _) (max_le ?_ ?_)
  · exact Real.le_sqrt_of_sq_le (hp.trans (le_max_left _ _))
  · exact
      Real.le_sqrt_of_sq_le
        (by
          rw [neg_sq]; exact hm.trans (le_max_right _ _))

/-- For b > 1 and T > 2b−1 every real x ≥ 3 satisfies the pointwise
Chebyshev bound with the second moments and the exact loss √x/T.
Combine signed monotonicity with the two second moment bounds. -/
theorem psi_le_ray_root {b T x : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (hx : 3 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiRayRoot b T x + Real.sqrt x / T := by
  exact (psi_le_ray_max hb hT hx).trans (add_le_add_left (psi_ray_max_le_root hb hT x) _)

/-- At b = 65/64 and T = √x, all real x ≥ 3 satisfy the fixed-line
bound with an additive one in the normalized error. The rate threshold
follows from x ≥ 3. There is no upper endpoint or zero hypothesis. -/
theorem psi_ray_fixed {x : ℝ} (hx : 3 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ psiRayMax (65 / 64) (Real.sqrt x) x + 1 ∧
      psiRayMax (65 / 64) (Real.sqrt x) x ≤ psiRayRoot (65 / 64) (Real.sqrt x) x := by
  have hb : (1 : ℝ) < 65 / 64 := by norm_num only
  have hT : 2 * (65 / 64) - 1 < Real.sqrt x := by
    rw [Real.lt_sqrt (by norm_num only)]
    linarith only [hx]
  have hX := Real.sqrt_pos.mpr (by linarith only [hx] : 0 < x)
  exact ⟨by simpa only [div_self hX.ne'] using psi_le_ray_max hb hT hx, psi_ray_max_le_root hb hT x⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
