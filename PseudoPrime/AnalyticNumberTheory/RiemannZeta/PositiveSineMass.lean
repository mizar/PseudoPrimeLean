/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A positive sine weight for the top half of the zero count -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Sum m sin(2γ/T) over positive ordinates γ through T, counting
analytic multiplicities m. For T>0 these are nonnegative weights
for the centered secant of the real phase at radius 2/T. -/
noncomputable def positiveSineMass (T : ℝ) : ℝ :=
  ∑ ρ ∈ positiveZeros T, (riemannZetaZeroMultiplicity ρ : ℝ) * Real.sin (2 / T * ρ.im)

/-- On [1,2] the sine is at least 5/6. Reflect the decreasing
part around π/2 and use the cubic lower bound at 1, which lets
one use the whole top half of the count with one coefficient. -/
private theorem sine_one_two {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 2) : 5 / 6 ≤ Real.sin x := by
  have hb : 5 / 6 ≤ Real.sin 1 := by
    linarith only [Real.sin_ge_sub_cube (zero_le_one : (0 : ℝ) ≤ 1)]
  have hp : -(Real.pi / 2) ≤ 1 := by linarith only [Real.pi_gt_three]
  rcases le_total x (Real.pi / 2) with h | h
  · exact hb.trans (Real.sin_le_sin_of_le_of_le_pi_div_two hp h h₁)
  rw [← Real.sin_pi_sub x]
  exact
    hb.trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two hp (by linarith only [h])
        (by linarith only [h₂, Real.pi_gt_three]))

/-- A positive zero through T>0 has angle 2γ/T in [0,2].
Its nonnegative multiplicity thus gives a nonnegative sine weight,
as required by the finite moment argument. -/
theorem positiveSine_nonneg {T : ℝ} (ht : 0 < T) {ρ : ℂ} (hz : ρ ∈ positiveZeros T) :
    0 ≤ (riemannZetaZeroMultiplicity ρ : ℝ) * Real.sin (2 / T * ρ.im) := by
  have h := ((mem_positiveZeros ht.le).mp hz).2.2
  refine
    mul_nonneg (Nat.cast_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (div_nonneg zero_le_two ht.le) h.1.le) ?_)
  rw [div_mul_eq_mul_div]
  exact
    ((div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left h.2 zero_le_two)).trans
      (by linarith only [Real.pi_gt_three])

/-- Restrict the sine mass to (T/2,T] under RH at positive T.
Rewrite the count at T/2 as a prefix and apply the sine bound to
each remaining term. A zero at the midpoint contributes only at right. -/
private theorem sine_mass_band (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T) :
    5 / 6 * (positiveZeroCount T - positiveZeroCount (T / 2)) ≤ positiveSineMass T := by
  have hp := (half_pos ht).le
  rw [← sum_positiveZeros_eq_count hRH ht.le, ← sum_positiveZeros_eq_count hRH hp, ←
    positiveZeros_prefix _ hp (half_le_self ht.le), Analysis.FiniteHeightAbel.heightPrefix, ←
    Finset.sum_sub_distrib, Finset.mul_sum, positiveSineMass]
  refine Finset.sum_le_sum (fun ρ hρ => ?_)
  by_cases h : ρ.im ≤ T / 2
  · rw [ite_eq_left h, sub_self, mul_zero]
    exact positiveSine_nonneg ht hρ
  have hu := ((mem_positiveZeros ht.le).mp hρ).2.2.2
  rw [ite_eq_right h, sub_zero, mul_comm (5 / 6 : ℝ)]
  refine mul_le_mul_of_nonneg_left (sine_one_two ?_ ?_) (Nat.cast_nonneg _)
  · rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith only [not_le.mp h]
  rw [div_mul_eq_mul_div, div_le_iff₀ ht]
  exact mul_le_mul_of_nonneg_left hu zero_le_two

/-- For positive T with log T ≥ 20 the sine mass dominates
(2/35)T log T even after paying the secant factor 1+1/T on RH.
Use the explicit top-half count and the height lower bound. -/
theorem positiveSineMass_lower (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) : 2 / 35 * (T * Real.log T) * (1 + 2 / T / 2) ≤ positiveSineMass T := by
  have hw := mul_nonneg ht.le (show 0 ≤ Real.log T by linarith only [hu])
  have h : 2 / T ≤ 1 / 50 := (div_le_iff₀ ht).mpr (by linarith only [phase_height_lower ht hu])
  linarith only [mul_le_mul_of_nonneg_left h hw, hw, positiveZeroCount_band hRH ht hu,
    sine_mass_band hRH ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
