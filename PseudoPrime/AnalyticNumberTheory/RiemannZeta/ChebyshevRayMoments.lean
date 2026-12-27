/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRaySignal
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayScale
public import PseudoPrime.Analysis.ExponentialRayTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two signed first moments and their square bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For center log x, direction d, line b and scale T, take the
first one-sided moment in the frequency variable. It uses the
zeta factor at rate T+d−bd with normalizing rate T+d. For signs d
the error in the monotonicity comparison is exactly √x/T. -/
noncomputable def psiRayFirst (b T x d : ℝ) : ℝ :=
  Real.exp (b * Real.log x) / Real.sqrt x *
    ((T + d) * Analysis.rayValue (T + d - b * d) d (Real.log x) (psiZetaLine b))

/-- The second one-sided moment at x is computed from the covariance
on the same line b at rate T+d−2bd, with normalizing rate T+d.
For signs d and T > 2b−1 with b > 1 this bounds the square of the
first moment. The translated line data do not depend on x. -/
noncomputable def psiRaySecond (b T x d : ℝ) : ℝ :=
  (Real.exp (b * Real.log x) / Real.sqrt x) ^ 2 *
    ((T + d) * Analysis.rayValue (T + d - 2 * b * d) d (Real.log x) (psiCovariance b))

/-- If b > 1, T > 2b−1 and d is a sign, all four rates needed in
the ray comparisons are positive. Verify the two signs separately
to obtain the same threshold for every integral. -/
theorem psiRay_rates {b T d : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (hd : d = 1 ∨ d = -1) :
    0 < T ∧ 0 < T + d ∧ 0 < T + d - b * d ∧ 0 < T + d - 2 * b * d := by
  rcases hd with rfl | rfl <;>
    exact
      ⟨by linarith only [hb, hT], by linarith only [hb, hT], by linarith only [hb, hT], by
        linarith only [hb, hT]⟩

/-- Whenever b > 1, T > 2b−1, x ≥ 3 and d is a sign, d times the
normalized error at x is at most d times the first frequency moment
plus √x/T. Integrate the signed monotonicity comparison and substitute
the absolutely convergent Fourier identity. -/
theorem psi_ray_first_bound {b T x d : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (hx : 3 ≤ x)
    (hd : d = 1 ∨ d = -1) :
    d * ((Chebyshev.psi x - x) / Real.sqrt x) ≤ d * psiRayFirst b T x d + Real.sqrt x / T := by
  obtain ⟨ht, hp, hc, _⟩ := psiRay_rates hb hT hd
  have hi := Analysis.integrableOn_ray (psiProfile_integrable_one_lt hb) hc hd (Real.log x)
  rw [psiRayFirst, rayValue_psiZetaLine hb hc hd]
  exact
    Analysis.ray_first_transfer (f := fun v => psiProfile b (Real.log x + d * v)) hp ht hd rfl hi
      (fun _ hv => psi_ray_point hx hd rfl hv b)

/-- For b > 1, T > 2b−1 and a sign d, the square of the first frequency
moment is at most the second one for every x. The middle decay rate
is the arithmetic mean of the other two, so the weighted Cauchy-Schwarz
inequality uses the probability density with rate T+d. -/
theorem psi_ray_sq_le_second {b T d : ℝ} (hb : 1 < b) (hT : 2 * b - 1 < T) (hd : d = 1 ∨ d = -1)
    (x : ℝ) : psiRayFirst b T x d ^ 2 ≤ psiRaySecond b T x d := by
  obtain ⟨_, hp, hc, hr⟩ := psiRay_rates hb hT hd
  have hi := Analysis.integrableOn_ray (psiProfile_integrable_one_lt hb) hc hd (Real.log x)
  have hs := Analysis.integrableOn_ray (psiProfile_sq_integrable hb) hr hd (Real.log x)
  rw [psiRayFirst, psiRaySecond, rayValue_psiZetaLine hb hc hd, rayValue_psiCovariance hb hr hd,
    mul_pow]
  exact
    mul_le_mul_of_nonneg_left
      (Analysis.ray_first_sq_le_second (f := fun v => psiProfile b (Real.log x + d * v)) hp
        (by ring) hi hs)
      (sq_nonneg _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
