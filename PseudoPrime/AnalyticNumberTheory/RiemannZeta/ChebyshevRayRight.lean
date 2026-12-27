/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRayBracket
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A signed approximation using only the right direction -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x ≥ exp(2) and v > 0 the single right increment of psi is
bounded by log x plus (x log x+1)(exp(2v)−1)/2. Use the elementary
real interval count and separate the logarithmic change. -/
private theorem psi_right_increment {x v : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hv : 0 < v) :
    Chebyshev.psi (Real.exp (Real.log x + v)) - Chebyshev.psi x ≤
      Real.log x + (x * Real.log x + 1) / 2 * (Real.exp (2 * v) - 1) := by
  have hp := zero_lt_one.trans_le hx
  have he := (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hv.le))
  have h := Arithmetic.psi_increment_le hx he
  rw [Real.log_exp, Real.exp_add, Real.exp_log hp, ← mul_sub_one] at h
  rw [Real.exp_add, Real.exp_log hp]
  exact h.trans (exp_ray_increment hp.le hl hv.le)

/-- The width of the right-hand bracket at T and x is the endpoint
jump allowance plus the normalized increment (x log x+1)/(T−1).
For x ≥ exp(2), b > 1 and T > 2b−1 it is independent of b.
Half this width is the error after centering. -/
noncomputable def psiRayWidth (T x : ℝ) : ℝ :=
  (Real.log x + (x * Real.log x + 1) / (T - 1)) / Real.sqrt x

/-- The right approximation uses a single real integral on line b.
Add the main term correction √x/T and subtract half the elementary
width. This is the center of an unconditional bracket for the
signed normalized Chebyshev error on x ≥ exp(2). -/
noncomputable def psiRayCenter (b T x : ℝ) : ℝ :=
  psiRayFirst b T x 1 + Real.sqrt x / T - psiRayWidth T x / 2

/-- For b > 1, T > 2b−1 and x ≥ exp(2), the first moment in direction
1 plus √x/T exceeds the normalized error by at most the right width.
Integrate the right increment estimate and divide by √x only after
the main term has been estimated. -/
theorem psi_ray_right_upper {x b T : ℝ} (hx : 1 ≤ x) (hl : 2 ≤ Real.log x) (hb : 1 < b)
    (hT : 2 * b - 1 < T) :
    psiRayFirst b T x 1 + Real.sqrt x / T ≤
      (Chebyshev.psi x - x) / Real.sqrt x + psiRayWidth T x := by
  exact
    psi_ray_bracket hx hb hT (U := Real.log x) (V := x * Real.log x + 1)
      (fun _ hv => psi_right_increment hx hl hv)

/-- Above exp(2) the absolute difference between the signed normalized
error and the one-integral center is at most half the right width
for every b > 1 and T > 2b−1. Combine the upper increment bound
and monotonicity at the same sign. No zero hypothesis is used. -/
theorem psi_ray_center_error {x b T : ℝ} (hx : 3 ≤ x) (hl : 2 ≤ Real.log x) (hb : 1 < b)
    (hT : 2 * b - 1 < T) :
    |(Chebyshev.psi x - x) / Real.sqrt x - psiRayCenter b T x| ≤ psiRayWidth T x / 2 := by
  have he := psi_ray_first_bound hb hT hx (d := 1) (Or.inl rfl)
  simp only [one_mul] at he
  have hu := psi_ray_right_upper (by linarith only [hx]) hl hb hT
  rw [psiRayCenter, abs_le]
  exact ⟨by linarith only [hu], by linarith only [he]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
