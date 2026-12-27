/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseResonance
public import PseudoPrime.Analysis.PhaseLagInterval
public import PseudoPrime.Analysis.PhasePowerIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit interval for a large positive zero phase -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At positive T with log T≥20, the scale W=T log T is at
least 300. This is the scale needed to round W/32 down to a
positive integer while retaining a lower bound W/36. -/
theorem phase_scale_large {T : ℝ} (ht : 0 < T) (hu : 20 ≤ Real.log T) : 300 ≤ T * Real.log T := by
  linarith only [mul_le_mul_of_nonneg_left hu ht.le, phase_height_lower ht hu]

/-- At positive T with log T≥20 set W=T log T. For 1≤k≤W/32
and B≥(W/k)^k, RH gives some x with B≤log x≤3B² and
|P(x,T)|>√(Wk)/25. Use the step B+1 and a radius at most one. -/
theorem exists_phase_in_interval (hRH : RiemannHypothesis) {T B : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) {k : ℕ} (hk : 0 < k) (hs : 32 * (k : ℝ) ≤ T * Real.log T)
    (hb : (T * Real.log T / k) ^ k ≤ B) :
    ∃ x : ℝ,
      0 < x ∧
        Real.log x ∈ Set.Icc B (3 * B ^ 2) ∧
        Real.sqrt (T * Real.log T * k) / 25 < |positivePhaseSum x T| := by
  have h₀ := (phase_scale_large ht hu).trans ((Analysis.phase_scale_le_power hk hs).trans hb)
  have hr : 2 / T ≤ 1 := (div_le_iff₀ ht).mpr (by linarith only [phase_height_lower ht hu])
  obtain ⟨d, hd, hd', z, hz, he⟩ := exists_positivePhase_large hRH ht hu (B + 1) hk hs
  refine ⟨Real.exp z, Real.exp_pos z, ?_, he⟩
  rw [Real.log_exp]
  exact
    Analysis.phase_lag_mem (by linarith only [h₀]) hr hd
      (hd'.trans (mul_le_mul_of_nonneg_left hb zero_le_two)) hz

/-- When W≥0 and 36k≥W the square-root bound √(Wk)/25 is
at least W/150. Square the nonnegative inequality and use 36k≥W
once to obtain a bound linear in W. -/
private theorem phase_root_lower {W : ℝ} {k : ℕ} (hw : 0 ≤ W) (hk : W ≤ 36 * (k : ℝ)) :
    W / 150 ≤ Real.sqrt (W * k) / 25 := by
  have h : W / 6 ≤ Real.sqrt (W * k) := by
    rw [Real.le_sqrt (div_nonneg hw (by norm_num only)) (mul_nonneg hw (Nat.cast_nonneg _))]
    linarith only [mul_le_mul_of_nonneg_left hk hw]
  linarith only [h]

/-- For each positive T with log T≥20 put W=T log T. On RH
some x has W/8≤log log x≤W/3 and |P(x,T)|>W/150. Choose the
power at scale W/32 and take B=exp(W/8) in the interval bound. -/
theorem exists_phase_proportional (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) :
    ∃ x : ℝ,
      Real.exp 50 ≤ x ∧
        Real.log (Real.log x) ∈ Set.Icc (T * Real.log T / 8) (T * Real.log T / 3) ∧
        T * Real.log T / 150 < |positivePhaseSum x T| := by
  have hw := phase_scale_large ht hu
  obtain ⟨k, hk, hs, hm, hb⟩ := Analysis.exists_phase_power_index hw
  obtain ⟨x, hx, hl, hp⟩ := exists_phase_in_interval hRH ht hu hk hs hb
  have hz := Real.log_le_log (Real.exp_pos _) hl.1
  have hy := Real.log_le_log ((Real.exp_pos _).trans_le hl.1) hl.2
  rw [Real.log_exp] at hz
  rw [Real.log_mul (by norm_num only) (pow_pos (Real.exp_pos _) 2).ne', Real.log_pow, Real.log_exp,
    Nat.cast_two] at hy
  have h₀ := Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hl.1)
  have h₁ := mul_le_mul_of_nonneg_left hu ht.le
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 3)
  refine ⟨x, (Real.le_log_iff_exp_le hx).mp ?_, ⟨hz, ?_⟩, ?_⟩
  · linarith only [h₀, hz, h₁, phase_height_lower ht hu]
  · linarith only [hy, hw, h₃]
  exact lt_of_le_of_lt (phase_root_lower (by linarith only [hw]) hm) hp

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
