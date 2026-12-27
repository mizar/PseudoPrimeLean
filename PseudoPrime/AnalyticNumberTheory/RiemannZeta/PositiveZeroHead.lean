/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positive ordinates in the signed zero head -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For y positive and T nonnegative, use twice the positive
reciprocal phase sum through T. This is the signed real head divided
by √y under RH. Each ordinate is included with its multiplicity. -/
noncomputable def positiveZeroHead (y T : ℝ) : ℝ :=
  2 * ∑ ρ ∈ positiveZeros T, positivePhase y ρ / ρ.im

/-- A positive ordinate cancels its own factor in the normalized
phase when multiplied by √y. Use the two nonvanishing denominators
to connect the Abel sum with the original power of y. -/
private theorem positivePhase_div_im {y : ℝ} (hy : 0 < y) (ρ : ℂ) (hi : 0 < ρ.im) :
    Real.sqrt y * (positivePhase y ρ / ρ.im) =
      (riemannZetaZeroMultiplicity ρ : ℝ) * ((y : ℂ) ^ ρ / ρ).re := by
  rw [positivePhase, ← mul_div_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hy).ne',
    mul_div_cancel_right₀ _ hi.ne']

/-- Under RH the real part of the signed zero sum up to T ≥ 0,
at a positive base y, is √y times the positive reciprocal phase head.
Use conjugate symmetry and cancel the ordinates. No simplicity
condition is used in the transfer to the integrated estimate. -/
theorem re_zero_sum_eq_positiveHead (hRH : RiemannHypothesis) {y T : ℝ} (hy : 0 < y) (hT : 0 ≤ T) :
    (∑ ρ ∈ zerosUpTo T, (riemannZetaZeroMultiplicity ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)).re =
      Real.sqrt y * positiveZeroHead y T := by
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h :=
    zero_sum_eq_two_positive hRH hT
      (fun ρ => (riemannZetaZeroMultiplicity ρ : ℝ) * ((y : ℂ) ^ ρ / ρ).re)
      (fun ρ hρ => by rw [multiplicity_conj_upTo hRH hT hρ, re_cpow_div_conj hy])
  rw [h, positiveZeroHead, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact
    Finset.sum_congr rfl fun ρ hρ => (positivePhase_div_im hy ρ ((Finset.mem_filter.mp hρ).2)).symm

/-- On RH the two-sided reciprocal sum up to T ≥ 0 equals twice
the multiplicity-weighted reciprocal sum of positive ordinates.
Conjugating a zero negates its ordinate and preserves its multiplicity.
This supplies the absolute estimate for the initial segment. -/
theorem reciprocal_eq_two_positive (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    zeroReciprocalSum T =
      2 * ∑ ρ ∈ positiveZeros T, (riemannZetaZeroMultiplicity ρ : ℝ) / ρ.im := by
  rw [zeroReciprocalSum_eq,
    zero_sum_eq_two_positive hRH hT _
      (fun ρ hρ => by rw [multiplicity_conj_upTo hRH hT hρ, Complex.conj_im, abs_neg])]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [abs_of_pos (Finset.mem_filter.mp hρ).2]

/-- Given RH, y positive and T nonnegative, the signed normalized
head through T is bounded by the two-sided reciprocal sum.
Apply the single-phase bound and use positivity of the ordinates.
The loss is confined to the chosen initial segment. -/
theorem abs_positiveZeroHead_le (hRH : RiemannHypothesis) {y T : ℝ} (hy : 0 < y) (hT : 0 ≤ T) :
    |positiveZeroHead y T| ≤ zeroReciprocalSum T := by
  rw [positiveZeroHead, abs_mul, abs_of_pos zero_lt_two, reciprocal_eq_two_positive hRH hT]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro ρ hρ
  have hi := ((mem_positiveZeros hT).mp hρ).2.2.1
  rw [abs_div, abs_of_pos hi]
  exact div_le_div_of_nonneg_right (abs_positivePhase_le hRH hy hT hρ) hi.le

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
