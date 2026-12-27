/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayMonotone
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An elementary bound for logarithmic displacements -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Between ordered arguments x and z above one, the change in
psi(t)−t is bounded by (z−x+1)M whenever M bounds both one and
log z. Use the elementary interval bound for the positive change
and monotonicity for the negative change. -/
private theorem psi_gap_ordered {x z M : ℝ} (hx : 1 ≤ x) (hz : x ≤ z) (hm : 1 ≤ M)
    (hl : Real.log z ≤ M) : |(Chebyshev.psi z - z) - (Chebyshev.psi x - x)| ≤ (z - x + 1) * M := by
  have h0 : 0 ≤ z - x + 1 := by linarith only [hz]
  have hu := (Arithmetic.psi_increment_le hx hz).trans (mul_le_mul_of_nonneg_left hl h0)
  have hd := le_mul_of_one_le_right h0 hm
  exact abs_le.mpr ⟨by linarith only [Chebyshev.psi_mono hz, hd], by linarith only [hu, hz]⟩

/-- The change of the Chebyshev error between x,z ≥ 1 costs at most
(|z−x|+1)M for M ≥ 1 bounding both logarithms. Reorder the endpoints
and use the same interval bound in each direction. -/
private theorem psi_gap_both {x z M : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (hm : 1 ≤ M)
    (hl : Real.log x ≤ M) (hr : Real.log z ≤ M) :
    |(Chebyshev.psi z - z) - (Chebyshev.psi x - x)| ≤ (|z - x| + 1) * M := by
  rcases le_total x z with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact psi_gap_ordered hx h hm hr
  · rw [abs_sub_comm, abs_sub_comm z x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact psi_gap_ordered hz h hm hl

/-- For x positive and a sign d, moving the logarithm by dv with
v ≥ 0 changes x by at most x(exp v−1). In the negative direction
use exp v + exp(−v) ≥ 2 from the two tangent inequalities. -/
private theorem exp_ray_displacement {x v d : ℝ} (hx : 0 < x) (hd : d = 1 ∨ d = -1) (hv : 0 ≤ v) :
    |Real.exp (Real.log x + d * v) - x| ≤ x * (Real.exp v - 1) := by
  rw [Real.exp_add, Real.exp_log hx, ← mul_sub_one, abs_mul, abs_of_pos hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  rcases hd with rfl | rfl
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hv))]
  · rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)))]
    linarith only [Real.add_one_le_exp v, Real.add_one_le_exp (-v)]

/-- For L ≥ 2 and v ≥ 0, (x(exp v−1)+1)(L+v) has a majorant affine
in exp(2v)−1 with coefficient (xL+1)/2. The tangent inequality
2v ≤ exp(2v)−1 controls the rounding term. The other term uses
L+v ≤ L(exp v+1)/2. -/
theorem exp_ray_increment {x L v : ℝ} (hx : 0 ≤ x) (hl : 2 ≤ L) (hv : 0 ≤ v) :
    (x * (Real.exp v - 1) + 1) * (L + v) ≤ L + (x * L + 1) / 2 * (Real.exp (2 * v) - 1) := by
  have hw := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hv)
  have hu : L + v ≤ L * (Real.exp v + 1) / 2 := by
    linarith only [Real.add_one_le_exp v, mul_le_mul_of_nonneg_right hl hw]
  have hm := mul_le_mul_of_nonneg_left hu (mul_nonneg hx hw)
  have ht := Real.add_one_le_exp (2 * v)
  rw [two_mul, Real.exp_add] at ht ⊢
  linarith only [hm, ht]

/-- At x ≥ exp(2), the absolute Chebyshev error of the shifted
argument with nonnegative logarithm is at most the original absolute
error plus an explicit affine function of exp(2v)−1. Combine both
directions before applying the logarithmic increment bound. -/
private theorem psi_shift_error {x v d : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hd : d = 1 ∨ d = -1)
    (hv : 0 ≤ v) (hy : 0 ≤ Real.log x + d * v) :
    |Chebyshev.psi (Real.exp (Real.log x + d * v)) - Real.exp (Real.log x + d * v)| ≤
      |Chebyshev.psi x - x| + Real.log x + (x * Real.log x + 1) / 2 * (Real.exp (2 * v) - 1) := by
  have hz := Real.one_le_exp_iff.mpr hy
  have hm : 1 ≤ Real.log x + v := by linarith only [hl, hv]
  have hr : Real.log (Real.exp (Real.log x + d * v)) ≤ Real.log x + v := by
    rw [Real.log_exp]
    rcases hd with rfl | rfl <;> linarith only [hv]
  have hg := psi_gap_both hx hz hm (le_add_of_nonneg_right hv) hr
  have he := exp_ray_displacement (zero_lt_one.trans_le hx) hd hv
  have ht :=
    hg.trans
      ((mul_le_mul_of_nonneg_right (add_le_add_left he 1) (zero_le_one.trans hm)).trans
        (exp_ray_increment (zero_le_one.trans hx) hl hv))
  have hu := (abs_le.mp ht)
  exact
    abs_le.mpr
      ⟨by linarith only [hu.1, neg_le_abs (Chebyshev.psi x - x)], by
        linarith only [hu.2, le_abs_self (Chebyshev.psi x - x)]⟩

/-- For any b and sign d at x ≥ exp(2), the restored error from
the zero-extended profile has the same affine bound for every v ≥ 0.
If the shifted logarithm is negative the restored error vanishes.
This estimate is valid without an upper cutoff on the ray. -/
theorem psi_ray_displacement {x v d : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hd : d = 1 ∨ d = -1)
    (hv : 0 ≤ v) (b : ℝ) :
    |Real.exp (b * (Real.log x + d * v)) * psiProfile b (Real.log x + d * v)| ≤
      |Chebyshev.psi x - x| + Real.log x + (x * Real.log x + 1) / 2 * (Real.exp (2 * v) - 1) := by
  by_cases hy : 0 ≤ Real.log x + d * v
  · rw [eq_sub_of_add_eq (psiProfile_restore b hy)]
    exact psi_shift_error hx hl hd hv hy
  · rw [psiProfile, Set.indicator_of_notMem hy, mul_zero, abs_zero]
    have hL : 0 ≤ Real.log x := Real.log_nonneg hx
    have hu := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg zero_le_two hv))
    exact
      add_nonneg (add_nonneg (abs_nonneg _) hL)
        (mul_nonneg
          (div_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hx) hL) zero_le_one) zero_le_two)
          hu)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
