/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.HorizontalLogXiRH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bernoulli parameters from horizontal Poisson kernels -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- One index per copy of a zero of xi. The finite fiber of ρ has
cardinality equal to the analytic order of xi at ρ, hence it is empty
at a nonzero value. This encodes multiplicities in a scalar product. -/
abbrev ZeroCopy :=
  (ρ : ℂ) × Fin (analyticOrderNatAt riemannXi ρ)

/-- The point at real displacement a from the critical line and
height t. This notation fixes the casts in horizontal estimates. -/
noncomputable def horizontalPoint (a t : ℝ) : ℂ :=
  ((1 / 2 + a : ℝ) : ℂ) + (t : ℂ) * Complex.I

/-- The horizontal displacement a times the real logarithmic
derivative of xi at height t. Under RH and for a positive displacement,
this is the mean of the associated Bernoulli product. -/
noncomputable def poissonMass (a t : ℝ) : ℝ :=
  a * (logDeriv riemannXi (horizontalPoint a t)).re

/-- The normalized Poisson weight for a single copy of a zero.
For positive displacement a it lies in [0,1] even when the height t
equals the ordinate of this zero. -/
noncomputable def poissonParam (a t : ℝ) (i : ZeroCopy) : ℝ :=
  a ^ 2 / (a ^ 2 + (t - i.1.im) ^ 2)

/-- The real part equals one half plus the real displacement. This
reduces right-half-plane hypotheses to positivity of a. -/
theorem horizontalPoint_re (a t : ℝ) : (horizontalPoint a t).re = 1 / 2 + a := by
  simp only [horizontalPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]

/-- The imaginary part of a horizontal point equals its height t.
This identifies the translate in every Poisson kernel. -/
theorem horizontalPoint_im (a t : ℝ) : (horizontalPoint a t).im = t := by
  simp only [horizontalPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, zero_mul, add_zero, zero_add]

/-- A point to the right of the line is not a zero under RH.
Apply the real-part theorem for the zeros of xi. -/
theorem horizontalPoint_ne (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    riemannXi (horizontalPoint a t) ≠ 0 := by
  intro he
  have h := xi_zero_re_eq_half_of_riemannHypothesis hRH he
  rw [horizontalPoint_re] at h
  exact (lt_add_of_pos_right _ ha).ne h.symm

/-- Each parameter is a quotient of nonnegative expressions, hence
nonnegative for arbitrary real a and t. -/
theorem poissonParam_nonneg (a t : ℝ) (i : ZeroCopy) : 0 ≤ poissonParam a t i := by
  exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- At positive displacement a, the extra square in the denominator
ensures every parameter is at most one. -/
theorem poissonParam_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) (i : ZeroCopy) :
    poissonParam a t i ≤ 1 := by
  exact
    (div_le_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _))).mpr
      (le_add_of_nonneg_right (sq_nonneg _))

/-- The parameters increase with positive displacement. Apply the
known pointwise comparison of scaled Poisson kernels. -/
theorem poissonParam_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) (i : ZeroCopy) :
    poissonParam a t i ≤ poissonParam b t i := by
  simpa only [poissonParam, ← mul_div_assoc, ← sq] using mul_poisson_mono (w := t - i.1.im) ha hab

/-- The whole mass increases with positive displacement by the
monotonicity of the scaled logarithmic derivative under RH. -/
theorem poissonMass_mono (hRH : RiemannHypothesis) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    poissonMass a t ≤ poissonMass b t := by exact mul_logDeriv_re_mono hRH t ha hab

/-- The sum in one finite fiber is the parameter times the zero
multiplicity. Reduce to a constant sum over Fin. -/
private theorem poissonParam_fiber (a t : ℝ) (ρ : ℂ) :
    ∑' j, poissonParam a t ⟨ρ, j⟩ =
      (analyticOrderNatAt riemannXi ρ : ℝ) * (a ^ 2 / (a ^ 2 + (t - ρ.im) ^ 2)) := by
  rw [tsum_fintype]
  simp only [poissonParam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Under RH the sums over the separate zero fibers add up to the
scaled Poisson mass. Multiply the known horizontal expansion by a. -/
private theorem hasSum_poissonParam_fiber (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (fun ρ => ∑' j, poissonParam a t ⟨ρ, j⟩) (poissonMass a t) := by
  have hs : 1 / 2 < (horizontalPoint a t).re := by
    rw [horizontalPoint_re]
    exact lt_add_of_pos_right _ ha
  refine ((hasSum_logDeriv_poisson hRH hs).mul_left a).congr_fun fun ρ => ?_
  rw [poissonParam_fiber, horizontalPoint_re, horizontalPoint_im, add_sub_cancel_left,
    mul_left_comm a, ← mul_div_assoc a a, ← sq]

/-- Under RH the sum of the parameters over repeated zeros equals
the scaled real logarithmic derivative at a positive displacement.
Nonnegativity allows ungrouping the convergent series over fibers. -/
theorem hasSum_poissonParam (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (poissonParam a t) (poissonMass a t) := by
  have hf := hasSum_poissonParam_fiber hRH ha t
  have hs :=
    (summable_sigma_of_nonneg (poissonParam_nonneg a t)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, hf.summable⟩
  rw [← hf.tsum_eq, ← hs.tsum_sigma]
  exact hs.hasSum

end PseudoPrime.AnalyticNumberTheory.RiemannXi
