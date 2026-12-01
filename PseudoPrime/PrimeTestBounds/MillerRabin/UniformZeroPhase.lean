/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! # Weighted zero mass and phase surplus -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A pointwise phase surplus on selected zeros contributes at least the
selected kernel mass times the phase threshold. Multiplicities can be included
in the index type or in the summands. -/
public theorem phase_surplus_ge_mass {ι : Type*} (s : Set ι) (w r : ι → ℝ) (δ : ℝ)
    (h₀ : ∀ i, 0 ≤ w i + r i) (hs : ∀ i ∈ s, δ * w i ≤ w i + r i)
    (hw : Summable (s.indicator w)) (hr : Summable (fun i ↦ w i + r i)) :
    δ * (∑' i, s.indicator w i) ≤ ∑' i, (w i + r i) := by
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hw.mul_left δ) hr
  intro i
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi]
    exact hs i hi
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact h₀ i

/-- For absolutely summable complex zero contributions, the selected mass
times the phase threshold is a lower bound for the full phase surplus. -/
public theorem phase_surplus_ge_complex_mass {ι : Type*} (s : Set ι) (z : ι → ℂ) (δ : ℝ)
    (hz : Summable (fun i ↦ ‖z i‖))
    (hs : ∀ i ∈ s, δ * ‖z i‖ ≤ ‖z i‖ + (z i).re) :
    δ * (∑' i, s.indicator (fun j ↦ ‖z j‖) i) ≤ ∑' i, (‖z i‖ + (z i).re) := by
  have hr : Summable (fun i ↦ (z i).re) := by
    apply Summable.of_norm
    exact hz.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦
      (Real.norm_eq_abs (z i).re).trans_le (Complex.abs_re_le_norm (z i)))
  apply phase_surplus_ge_mass s (fun i ↦ ‖z i‖) (fun i ↦ (z i).re) δ _ hs
    (hz.indicator s) (hz.add hr)
  intro i
  linarith only [(neg_le_abs (z i).re).trans (Complex.abs_re_le_norm (z i))]

/-- For absolutely summable zero terms, the signed real sum equals the
absolute mass less the phase surplus. -/
public theorem signed_zero_sum_eq_mass_sub {ι : Type*} (z : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) :
    -(∑' i, (z i).re) = (∑' i, ‖z i‖) - ∑' i, (‖z i‖ + (z i).re) := by
  have hr : Summable (fun i ↦ (z i).re) :=
    Summable.of_norm_bounded hz (fun i ↦
      (Real.norm_eq_abs (z i).re).trans_le (Complex.abs_re_le_norm (z i)))
  rw [hz.tsum_add hr]
  linarith only

/-- Subtract the certified selected mass from any upper bound on the absolute
zero mass to bound the signed zero term in the explicit formula. -/
public theorem signed_zero_sum_le_of_phase {ι : Type*} (s : Set ι) (z : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) {δ M : ℝ}
    (hs : ∀ i ∈ s, δ * ‖z i‖ ≤ ‖z i‖ + (z i).re) (hM : (∑' i, ‖z i‖) ≤ M) :
    -(∑' i, (z i).re) ≤ M - δ * ∑' i, s.indicator (fun j ↦ ‖z j‖) i := by
  rw [signed_zero_sum_eq_mass_sub z hz]
  exact sub_le_sub hM (phase_surplus_ge_complex_mass s z δ hz hs)

end PseudoPrime.PrimeTestBounds.MillerRabin
