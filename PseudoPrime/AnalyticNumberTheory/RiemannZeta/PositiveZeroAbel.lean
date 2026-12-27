/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroHead
public import PseudoPrime.Analysis.HeightReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A clamped initial segment in the signed head -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For A positive and a height g in (0,A], a real coefficient
of magnitude at most m contributes at most m(1/g−1/A) in absolute
value. Factor out the nonnegative reciprocal difference so that
the full count subtraction survives the triangle inequality. -/
private theorem abs_clamped_term {v m g A : ℝ} (hv : |v| ≤ m) (hg : 0 < g) (ha : g ≤ A) :
    |v / g - v / A| ≤ m / g - m / A := by
  have hn := sub_nonneg.mpr (one_div_le_one_div_of_le hg ha)
  simp only [one_div] at hn
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right hv hn

/-- At y > 0 and cutoff A > 0 under RH, subtract twice the phase
sum divided by A from the reciprocal head. The absolute value is
at most the full reciprocal sum minus the full count divided by A.
This retains the endpoint correction when the high segment is bounded. -/
theorem positiveHead_clamped_le (hRH : RiemannHypothesis) {y A : ℝ} (hy : 0 < y) (ha : 0 < A) :
    |positiveZeroHead y A - 2 * (positivePhaseSum y A / A)| ≤
      zeroReciprocalSum A - zeroCount A / A := by
  rw [positiveZeroHead, positivePhaseSum, reciprocal_eq_two_positive hRH ha.le,
    zeroCount_eq_two_positive hRH ha.le, ← sum_positiveZeros_eq_count hRH ha.le, mul_div_assoc, ←
    mul_sub, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro ρ hρ
  have ht := ((mem_positiveZeros ha.le).mp hρ).2.2
  exact abs_clamped_term (abs_positivePhase_le hRH hy ha.le hρ) ht.1 ht.2

/-- For y real and positive ordered cutoffs A ≤ T the phase
prefix divided by the squared height is interval integrable on [A,T].
Restrict the ledger at T to each smaller height so that the finite
prefix integrability lemma applies without varying the index set. -/
theorem integrable_positivePhaseSum (y : ℝ) {A T : ℝ} (ha : 0 < A) (hat : A ≤ T) :
    IntervalIntegrable (fun t => positivePhaseSum y t * (1 / t ^ 2)) MeasureTheory.volume A T := by
  apply
    (Analysis.integrable_prefix_inv_sq (positiveZeros T) Complex.im (positivePhase y) ha hat).congr
  intro t ht
  rw [Set.uIoc_of_le hat] at ht
  simp only [positiveZeros_prefix (positivePhase y) (ha.le.trans ht.1.le) ht.2, positivePhaseSum]

/-- For A positive and T ≥ A, the normalized signed head at T
equals a clamped term at A plus twice the final prefix divided by T
and twice the prefix integral against 1/t². Apply finite Abel
summation, replacing every prefix with the actual ledger at its cutoff. -/
theorem positiveHead_abel (y : ℝ) {A T : ℝ} (ha : 0 < A) (hat : A ≤ T) :
    positiveZeroHead y T =
      (positiveZeroHead y A - 2 * (positivePhaseSum y A / A)) +
        2 * (positivePhaseSum y T / T + ∫ t in A..T, positivePhaseSum y t * (1 / t ^ 2)) := by
  have ht := ha.le.trans hat
  have h :=
    Analysis.height_reciprocal_eq (positiveZeros T) Complex.im (positivePhase y) ha hat
      (fun _ hρ => ((mem_positiveZeros ht).mp hρ).2.2.2)
  have he :
    (∫ t in A..T,
        Analysis.FiniteHeightAbel.heightPrefix (positiveZeros T) Complex.im (positivePhase y) t *
          (1 / t ^ 2)) =
      ∫ t in A..T, positivePhaseSum y t * (1 / t ^ 2) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hat]
    intro t h'
    simp only [positiveZeros_prefix (positivePhase y) (ha.le.trans h'.1) h'.2, positivePhaseSum]
  rw [positiveZeros_prefix _ ha.le hat, positiveZeros_prefix _ ha.le hat, he] at h
  rw [positiveZeroHead, h, positiveZeroHead, positivePhaseSum, positivePhaseSum]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
