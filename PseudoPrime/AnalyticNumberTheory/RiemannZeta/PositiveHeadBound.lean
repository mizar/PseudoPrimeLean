/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroAbel
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ReciprocalCountDifference
public import PseudoPrime.Analysis.HeightPowerIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit bounds from the signed phase above a cutoff -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a cutoff A ≥ 100 the elementary expression
(log A−log(2π)−1)²/(2π) + 0.1275 − 1.5/A bounds the clamped
initial segment on RH. It retains the count contribution without
requiring any input about higher zeros. -/
noncomputable def phaseInitial (A : ℝ) : ℝ :=
  (Real.log A - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 - (3 / 2) / A

/-- Under RH with y > 0, 100 ≤ A ≤ T and 0 < c ≤ 1, suppose the
absolute phase prefix divided by t is at most B t^(−c) throughout
[A,T], with B ≥ 0. Then the normalized signed head is bounded by
the clamped initial estimate plus 2B A^(−c)/c. Apply Abel summation
and absorb the terminal value into the power integral. -/
theorem positiveHead_le_of_phase (hRH : RiemannHypothesis) {y A T B c : ℝ} (hy : 0 < y)
    (ha : 100 ≤ A) (hat : A ≤ T) (hb : 0 ≤ B) (hc : 0 < c) (hc' : c ≤ 1)
    (hg : ∀ t ∈ Set.Icc A T, |positivePhaseSum y t| / t ≤ B * t ^ (-c)) :
    |positiveZeroHead y T| ≤ phaseInitial A + 2 * (B * A ^ (-c) / c) := by
  have hp : 0 < A := by linarith only [ha]
  have h₁ := (positiveHead_clamped_le hRH hy hp).trans (reciprocal_sub_count_le hRH ha)
  have h₂ := Analysis.abs_height_tail_le hp hat hb hc hc' (integrable_positivePhaseSum y hp hat) hg
  rw [positiveHead_abel y hp hat]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ zero_le_two)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
