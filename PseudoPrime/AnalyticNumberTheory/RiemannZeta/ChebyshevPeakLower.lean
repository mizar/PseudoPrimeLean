/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseInterval
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PhasePeakTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A necessary remainder in the Chebyshev phase estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- In the interval T log T/8 ≤ log log x ≤ T log T/3
with positive T and log T ≥ 20, the second logarithm lies
between T and T². Use log T ≤ T−1 for the upper endpoint. -/
private theorem phase_second_bounds {x T : ℝ} (ht : 0 < T) (hu : 20 ≤ Real.log T)
    (hi : Real.log (Real.log x) ∈ Set.Icc (T * Real.log T / 8) (T * Real.log T / 3)) :
    T ≤ Real.log (Real.log x) ∧ Real.log (Real.log x) ≤ T * T := by
  constructor
  · linarith only [hi.1, ht, mul_le_mul_of_nonneg_left hu ht.le]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) ht.le
  linarith only [hi.2, hh, ht, mul_self_nonneg T]

/-- At x ≥ exp(50) in the resonance interval for T, the power
cutoff is at most T and T is at most log x. Compare the third
logarithm with log T to verify the actual splitting height. -/
private theorem phase_interval_cutoff {x T : ℝ} (hx : Real.exp 50 ≤ x) (ht : 0 < T)
    (hu : 20 ≤ Real.log T)
    (hi : Real.log (Real.log x) ∈ Set.Icc (T * Real.log T / 8) (T * Real.log T / 3)) :
    powerEntrance x ≤ T ∧ T ≤ Real.log x := by
  have hl := (phase_second_bounds ht hu hi).1
  have hv : Real.log T ≤ Analysis.tripleLog x := Real.log_le_log ht hl
  constructor
  · rw [powerEntrance_eq hx, div_le_iff₀ (by linarith only [hu, hv])]
    linarith only [hi.2, mul_le_mul_of_nonneg_left hv ht.le, mul_le_mul_of_nonneg_left hu ht.le, ht]
  have hp : 0 < Real.log x := by linarith only [phase_log_lower hx]
  linarith only [hl, Real.log_le_sub_one_of_pos hp]

/-- For log T ≥ 20 and T>0, RH gives a single x ≥ exp(50)
with T log T/8 ≤ log log x ≤ T log T/3. At that x the measured
power peak exceeds (log log log x)/300 for every width function.
The conclusion concerns the remainder in the upper bound, not
the actual Chebyshev error. -/
theorem exists_psiPowerPeak_large (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) :
    ∃ x : ℝ,
      Real.exp 50 ≤ x ∧
        Real.log (Real.log x) ∈ Set.Icc (T * Real.log T / 8) (T * Real.log T / 3) ∧
        ∀ d : ℝ → ℝ, Analysis.tripleLog x / 300 < psiPowerPeak x d := by
  obtain ⟨x, hx, hi, hp⟩ := exists_phase_proportional hRH ht hu
  obtain ⟨ha, hb⟩ := phase_interval_cutoff hx ht hu hi
  obtain ⟨hl, hr⟩ := phase_second_bounds ht hu hi
  have hv := Real.log_le_log (ht.trans_le hl) hr
  rw [Real.log_mul ht.ne' ht.ne'] at hv
  refine ⟨x, hx, hi, fun d => lt_of_lt_of_le ?_ (phase_le_psiPowerPeak hRH d hx ha hb)⟩
  rw [Analysis.tripleLog, lt_div_iff₀ ht]
  linarith only [hp, mul_le_mul_of_nonneg_left hv ht.le]

/-- On RH, for any two real thresholds B and R there is an
x>B with power peak greater than R for all width functions.
Choose log T beyond both thresholds and apply the explicit
lower bound, ruling out any uniform constant in this estimate. -/
theorem psiPowerPeak_unbounded (hRH : RiemannHypothesis) (B R : ℝ) :
    ∃ x : ℝ, B < x ∧ ∀ d : ℝ → ℝ, R < psiPowerPeak x d := by
  let u := max 20 (max B (300 * R))
  have ht := Real.exp_pos u
  have hu : 20 ≤ Real.log (Real.exp u) := by
    rw [Real.log_exp]
    exact le_max_left _ _
  obtain ⟨x, hx, hi, hp⟩ := exists_psiPowerPeak_large hRH ht hu
  have hv : u ≤ Analysis.tripleLog x := by
    have h := Real.log_le_log ht (phase_second_bounds ht hu hi).1
    rw [Real.log_exp] at h
    exact h
  have hm : max B (300 * R) ≤ u := le_max_right _ _
  have hb := (le_max_left _ _).trans (hm.trans hv)
  have hr := (le_max_right _ _).trans (hm.trans hv)
  have h₀ := Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hx)
  refine ⟨x, ?_, fun d => lt_of_le_of_lt ?_ (hp d)⟩
  · linarith only [hb, (phaseTriple_range hx).2, h₀, phase_log_lower hx]
  linarith only [hr]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
