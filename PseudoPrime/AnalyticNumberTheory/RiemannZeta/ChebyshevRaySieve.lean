/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayBracket
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSiftedPsi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One-sided rational averages with the existing interval sieve -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a sieve parameter u ≥ 43, this is the additive term
231.04 exp(u/2)/u²+exp(u/4) in the existing interval sieve,
before multiplication by the logarithm of the upper endpoint.
It does not depend on the ray variable. -/
noncomputable def raySieveCost (u : ℝ) : ℝ :=
  231.04 * Real.exp (u / 2) / u ^ 2 + Real.exp (u / 4)

/-- For x ≥ exp(2), T > 1 and u ≥ 43, the right bracket has this
width when using the interval sieve. The two terms are the
continuous increment and the sieve cost. This form facilitates
a direct choice of u as a function of x and T. -/
noncomputable def psiRaySieveWidth (u T x : ℝ) : ℝ :=
  (Real.log x * (x / ((1 / 4 + 0.5 / u) * u) + T * raySieveCost u)) / (Real.sqrt x * (T - 1))

/-- The signed estimate obtained by centering the sieve bracket.
For b > 1 and T > 2b−1 use just the right first moment at x,
correct the main term by √x/T and subtract half the sieve width.
The same integral works for all choices of u ≥ 43. -/
noncomputable def psiRaySieveCenter (u b T x : ℝ) : ℝ :=
  psiRayFirst b T x 1 + Real.sqrt x / T - psiRaySieveWidth u T x / 2

/-- If L ≥ 2, v ≥ 0 and A,B ≥ 0, then (A(exp v−1)+B)(L+v)
is bounded by BL+(A+B)L(exp(2v)−1)/2. Use the exponential tangent
bound on the two terms separately. This treats general sieve costs. -/
private theorem sieve_ray_affine {L v A B : ℝ} (hl : 2 ≤ L) (hv : 0 ≤ v) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (A * (Real.exp v - 1) + B) * (L + v) ≤ B * L + (A + B) * L / 2 * (Real.exp (2 * v) - 1) := by
  have hw := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hv)
  have hu : L + v ≤ L * (Real.exp v + 1) / 2 := by
    linarith only [Real.add_one_le_exp v, mul_le_mul_of_nonneg_right hl hw]
  have hm := mul_le_mul_of_nonneg_left hu (mul_nonneg ha hw)
  have hg := mul_le_mul_of_nonneg_left hu hb
  have ht :=
    mul_nonneg (mul_nonneg hb (by linarith only [hl] : 0 ≤ L)) (mul_nonneg (Real.exp_pos v).le hw)
  rw [two_mul, Real.exp_add]
  linarith only [hm, hg, ht]

/-- For u ≥ 43, x ≥ exp(2) and v > 0, the existing interval sieve
gives the indicated affine bound for the right increment.
The logarithm at the upper endpoint is log x+v. No upper bound
on that endpoint is required by the sieve. -/
private theorem psi_sieve_increment {u x v : ℝ} (hu : 43 ≤ u) (hx : 1 ≤ x) (hl : 2 ≤ Real.log x)
    (hv : 0 < v) :
    Chebyshev.psi (Real.exp (Real.log x + v)) - Chebyshev.psi x ≤
      raySieveCost u * Real.log x +
        (x / ((1 / 4 + 0.5 / u) * u) + raySieveCost u) * Real.log x / 2 *
          (Real.exp (2 * v) - 1) := by
  have hp := zero_lt_one.trans_le hx
  have h0 : 0 < u := by linarith only [hu]
  have he := (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hv.le))
  have h := medium_psi_interval hu hp.le he (hx.trans he)
  have ha :=
    div_nonneg hp.le
      (mul_nonneg
        (add_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 4)
          (div_nonneg (by norm_num only : (0 : ℝ) ≤ 0.5) h0.le))
        h0.le)
  have hb : 0 ≤ raySieveCost u :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num only) (Real.exp_pos _).le) (sq_nonneg _))
      (Real.exp_pos _).le
  rw [Real.log_exp, Real.exp_add, Real.exp_log hp, ← mul_sub_one, ← div_mul_eq_mul_div,
    add_assoc (_ * (Real.exp v - 1))] at h
  rw [Real.exp_add, Real.exp_log hp]
  exact h.trans (sieve_ray_affine hl hv.le ha hb)

/-- Normalize the affine increment allowance with T > 1. Combining
both contributions over the common denominator gives the sieve
width formula, with no division by the sieve parameter needed here. -/
private theorem sieve_ray_width {T : ℝ} (ht : 1 < T) (L A B X : ℝ) :
    (B * L + (A + B) * L / (T - 1)) / X = L * (A + T * B) / (X * (T - 1)) := by
  rw [mul_comm X, ← div_div]
  apply congrArg (· / X)
  rw [eq_div_iff (sub_pos.mpr ht).ne', add_mul, div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  ring

/-- For u ≥ 43, x ≥ exp(2), b > 1 and T > 2b−1, the single
right integral after centering differs from the signed normalized
Chebyshev error by at most half the sieve width. Apply the interval
sieve before integration and use monotonicity for the other side.
This comparison is valid without RH. -/
theorem psi_ray_sieve_error {u x b T : ℝ} (hu : 43 ≤ u) (hx : 3 ≤ x) (hl : 2 ≤ Real.log x)
    (hb : 1 < b) (hT : 2 * b - 1 < T) :
    |(Chebyshev.psi x - x) / Real.sqrt x - psiRaySieveCenter u b T x| ≤
      psiRaySieveWidth u T x / 2 := by
  have h1 : 1 ≤ x := by linarith only [hx]
  have hr := psi_ray_bracket h1 hb hT (fun _ hv => psi_sieve_increment hu h1 hl hv)
  rw [sieve_ray_width (by linarith only [hb, hT] : 1 < T)] at hr
  have he := psi_ray_first_bound hb hT hx (d := 1) (Or.inl rfl)
  simp only [one_mul] at he
  rw [psiRaySieveCenter, psiRaySieveWidth, abs_le]
  exact ⟨by linarith only [hr], by linarith only [he]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
