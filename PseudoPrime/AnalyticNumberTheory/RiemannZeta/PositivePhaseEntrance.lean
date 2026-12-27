/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadLow32
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadScale
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ReciprocalCountDifference
public import PseudoPrime.Analysis.IteratedLogWeight
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Choosing the lower and upper heights for the triple logarithm -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x ≥ exp(50), the lower cutoff is max(32,log log x).
It tends to infinity but keeps the initial squared logarithm on
the scale of (log log log x)². The cutoff 32 ensures positivity
of the logarithmic weight and uses the small certified head. -/
noncomputable def phaseEntrance (x : ℝ) : ℝ :=
  max 32 (Real.log (Real.log x))

/-- When x ≥ exp(50) and D ≥ 1, the upper height D²√x log x
is at least √x and at least log x. Use the two unit lower
bounds to compare both logarithmic cutoffs with that height. -/
private theorem phaseHeight_ge {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    Real.sqrt x ≤ phaseHeight x D ∧ Real.log x ≤ phaseHeight x D := by
  have h₁ : 1 ≤ Real.sqrt x := by linarith only [phase_sqrt_large hx]
  have h₂ : 1 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have h₃ : 1 ≤ D ^ 2 := one_le_pow₀ hd
  have hh := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg x)
  rw [one_mul] at hh
  exact
    ⟨hh.trans (le_mul_of_one_le_right (zero_le_one.trans (h₁.trans hh)) h₂),
      le_mul_of_one_le_left (zero_le_one.trans h₂) (h₁.trans hh)⟩

/-- For x ≥ exp(50) and D ≥ 1 the upper height has logarithm at
least 25 and is at least the lower cutoff. Compare with both √x
and log x to meet the requirements of the weighted integral. -/
theorem phaseEntrance_range {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    phaseEntrance x ≤ phaseHeight x D ∧ 25 ≤ Real.log (phaseHeight x D) := by
  have h := phaseHeight_ge hx hd
  have hl := phase_log_lower hx
  have hp := (Real.exp_pos _).trans_le hx
  have hs := Real.log_le_log (Real.sqrt_pos.mpr hp) h.1
  rw [Real.log_sqrt hp.le] at hs
  have hq := Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith only [hl])
  exact
    ⟨max_le (by linarith only [phaseHeight_large hx hd]) (by linarith only [hq, h.2]), by
      linarith only [hs, hl]⟩

/-- At x ≥ exp(50) and 1 ≤ D ≤ log x the squared triple logarithm
at the upper height is at most the one at x. Use positivity at
height 32 before applying monotonicity of logarithms and squares. -/
theorem phaseHeight_tripleLog_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D)
    (hu : D ≤ Real.log x) :
    Analysis.tripleLog (phaseHeight x D) ^ 2 ≤ Analysis.tripleLog x ^ 2 := by
  have ht : 32 ≤ phaseHeight x D := by linarith only [phaseHeight_large hx hd]
  have hp := Analysis.phase_logs_pos ht
  have he : Real.log (phaseHeight x D) ≤ Real.log x := by
    linarith only [log_phaseHeight_le hx hd hu, hd, hu]
  apply
    pow_le_pow_left₀
      (show 0 ≤ Analysis.tripleLog (phaseHeight x D) by
        linarith only [Analysis.tripleLog_lower_32 ht])
  exact Real.log_le_log hp.2 (Real.log_le_log hp.1 he)

/-- For z ≥ 3.46 the shifted square plus 0.1275 and 1/8
is below z²/(2π). Factor the difference of the squares, using
the existing rational bounds for log(2π), to absorb the constant
terms for cutoffs at least 100. -/
private theorem phase_shift_absorb {z : ℝ} (hz : 346 / 100 ≤ z) :
    (z - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 + 1 / 8 ≤
      z ^ 2 / (2 * Real.pi) := by
  have h₁ : 2 ≤ Real.log (2 * Real.pi) + 1 := by linarith only [Analysis.log_two_mul_pi_gt]
  have h₂ : 3 ≤ 2 * z - (Real.log (2 * Real.pi) + 1) := by
    linarith only [hz, Analysis.log_two_mul_pi_lt]
  have hp := mul_le_mul h₁ h₂ (by norm_num only) (by linarith only [h₁])
  rw [le_div_iff₀ (mul_pos zero_lt_two Real.pi_pos), add_mul, add_mul,
    div_mul_cancel₀ _ (mul_pos zero_lt_two Real.pi_pos).ne']
  linarith only [hp, Real.pi_lt_four]

/-- For 32 ≤ A the cost of the clamped head through A plus 1/8
is at most (log A)²/(2π) on RH. Through 100 the measured count
and reciprocal bound suffice. Above 100 use the shifted square. -/
private theorem clamped_large_le (hRH : RiemannHypothesis) {A : ℝ} (ha : 32 ≤ A) :
    zeroReciprocalSum A - zeroCount A / A + 1 / 8 ≤ Real.log A ^ 2 / (2 * Real.pi) := by
  have hp : 0 < A := by linarith only [ha]
  have hlog := Analysis.log_lower_32 ha
  rcases le_total A 100 with h | h
  · obtain ⟨hn, hr⟩ := reciprocal_anchor_of_RH hRH
    have h₁ := reciprocal_sub_count_mono hRH hp h
    rw [hn] at h₁
    have he : 1 ≤ Real.log A ^ 2 / (2 * Real.pi) := by
      rw [le_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
      linarith only [Real.pi_lt_four, pow_le_pow_left₀ (by norm_num only) hlog 2]
    linarith only [he, hr, h₁]
  · have he := phase_shift_absorb (z := Real.log A) (by linarith only [hlog])
    linarith only [he, reciprocal_sub_count_le hRH h,
      div_nonneg (by norm_num only : (0 : ℝ) ≤ 3 / 2) hp.le]

/-- On RH for x ≥ exp(50), D ≥ 8 and A = max(32, log log x),
the clamped reciprocal cost plus 1/D is at most (log log log x)²/(2π).
Use the separate height-32 estimate when log log x is below 32.
This leaves the full measured phase coefficient for the higher zeros. -/
theorem phaseEntrance_le (hRH : RiemannHypothesis) {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 8 ≤ D) :
    zeroReciprocalSum (phaseEntrance x) - zeroCount (phaseEntrance x) / phaseEntrance x + 1 / D ≤
      Analysis.tripleLog x ^ 2 / (2 * Real.pi) := by
  have hinv := one_div_le_one_div_of_le (by norm_num only) hd
  rw [phaseEntrance, Analysis.tripleLog]
  rcases le_total (Real.log (Real.log x)) 32 with h | h
  · rw [max_eq_left h]
    have hl := Analysis.log_log_lower_50 (phase_log_lower hx)
    have he : 26 / 100 ≤ Real.log (Real.log (Real.log x)) ^ 2 / (2 * Real.pi) := by
      rw [le_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
      linarith only [Real.pi_lt_d6, pow_le_pow_left₀ (by norm_num only) hl 2]
    linarith only [hinv, reciprocal_sub_count_32 hRH, he]
  · rw [max_eq_right h]
    linarith only [clamped_large_le hRH h, hinv]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
