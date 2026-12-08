/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Fourier bounds for piecewise affine functions -/

public section

namespace PseudoPrime.Analysis

/-- Integrating an affine function against a complex exponential gives
endpoint terms and an integral weighted by the constant cell slope. -/
theorem affine_fourier_cell (a b : ℝ) (c d z : ℂ) :
    z * (∫ x in a..b, (c + d * (x : ℂ)) * Complex.exp (z * (x : ℂ))) =
      (c + d * (b : ℂ)) * Complex.exp (z * (b : ℂ)) -
        (c + d * (a : ℂ)) * Complex.exp (z * (a : ℂ)) -
        ∫ x in a..b, d * Complex.exp (z * (x : ℂ)) := by
  let u (x : ℝ) := c + d * (x : ℂ)
  let v (x : ℝ) := Complex.exp (z * (x : ℂ))
  have hu (x : ℝ) : HasDerivAt u d x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, u] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul d).const_add c
  have hv (x : ℝ) : HasDerivAt v (z * v x) x := by
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).cexp
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, v, mul_one, mul_comm] using hd
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ (hv x).continuousAt
  have h :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun x _ ↦ (hu x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hv x).continuousAt.continuousWithinAt) (fun x _ ↦ hu x) (fun x _ ↦ hv x)
      (continuous_const.intervalIntegrable a b) ((continuous_const.mul hvc).intervalIntegrable a b)
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_congr fun x _ ↦ by ring).trans h

/-- For a continuous piecewise affine function vanishing at the outer endpoints,
the endpoint terms telescope in the Fourier integral. The remaining bound is
the sum of the cell widths weighted by absolute slopes. -/
theorem affine_fourier_partition {N : ℕ} {f : ℝ → ℂ} (hf : Continuous f) (a : ℕ → ℝ) (c d : ℕ → ℂ)
    (ha : Monotone a) (hcell : ∀ i < N, ∀ x ∈ Set.Icc (a i) (a (i + 1)), f x = c i + d i * (x : ℂ))
    (h0 : f (a 0) = 0) (hN : f (a N) = 0) {z : ℂ} (hz : z.re = 0) :
    ‖z‖ * ‖∫ x in a 0..a N, f x * Complex.exp (z * (x : ℂ))‖ ≤
      ∑ i ∈ Finset.range N, ‖d i‖ * (a (i + 1) - a i) := by
  let v (x : ℝ) := Complex.exp (z * (x : ℂ))
  let F (i : ℕ) := f (a i) * v (a i)
  let A (i : ℕ) := ∫ x in a i..a (i + 1), f x * v x
  let B (i : ℕ) := ∫ x in a i..a (i + 1), d i * v x
  have hstep (i : ℕ) (hi : i < N) : z * A i = F (i + 1) - F i - B i := by
    have hle := ha (Nat.le_succ i)
    have hleft : a i ∈ Set.Icc (a i) (a (i + 1)) := ⟨le_rfl, hle⟩
    have hright : a (i + 1) ∈ Set.Icc (a i) (a (i + 1)) := ⟨hle, le_rfl⟩
    have hA : A i = ∫ x in a i..a (i + 1), (c i + d i * (x : ℂ)) * v x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      change f x * v x = (c i + d i * (x : ℂ)) * v x
      rw [hcell i hi x hx]
    rw [hA]
    dsimp only [F, B, v]
    rw [hcell i hi _ hleft, hcell i hi _ hright]
    exact affine_fourier_cell _ _ _ _ _
  have hint : Continuous (fun x ↦ f x * v x) :=
    hf.mul
      (by
        unfold v; fun_prop)
  have he : z * (∫ x in a 0..a N, f x * v x) = -(∑ i ∈ Finset.range N, B i) := by
    rw [←
      intervalIntegral.sum_integral_adjacent_intervals
        (fun i _ ↦ hint.intervalIntegrable (a i) (a (i + 1))),
      Finset.mul_sum]
    change ∑ i ∈ Finset.range N, z * A i = _
    rw [Finset.sum_congr rfl (fun i hi ↦ hstep i (Finset.mem_range.mp hi))]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub F]
    simp only [F, h0, hN, zero_mul, sub_self, zero_sub]
  have hv (x : ℝ) : ‖v x‖ = 1 := by
    simp only [v, Complex.norm_exp, Complex.mul_re, hz, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_self, Real.exp_zero]
  rw [← norm_mul, he, norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hle := ha (Nat.le_succ i)
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1)) (f := fun x ↦
      d i * v x) (C := ‖d i‖) (fun x _ ↦ by rw [norm_mul, hv, mul_one])
  simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using h

end PseudoPrime.Analysis
