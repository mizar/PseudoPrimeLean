/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ClampedZeroCost
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveLogCutoff
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower cutoff with the second logarithmic term -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At x ≥ exp(50) and v = log log log x, the power estimate
starts at exp(v−log v), equivalently (log log x)/v. The exact
logarithm of the cutoff will retain the term −2v log v when
the initial cost is expanded. -/
noncomputable def powerEntrance (x : ℝ) : ℝ :=
  Real.exp (Analysis.tripleLog x - Real.log (Analysis.tripleLog x))

/-- For every x ≥ exp(50), the exponential cutoff equals the
second logarithm divided by the third one. Expand the exponential
of the difference at the positive logarithms. This form gives a
direct evaluation without exponentials. -/
theorem powerEntrance_eq {x : ℝ} (hx : Real.exp 50 ≤ x) :
    powerEntrance x = Real.log (Real.log x) / Analysis.tripleLog x := by
  have hv := zero_lt_one.trans_le (phaseTriple_range hx).1
  have hp :=
    (Analysis.phase_logs_pos (show 32 ≤ Real.log x by linarith only [phase_log_lower hx])).1
  rw [powerEntrance, Real.exp_sub, Real.exp_log hv]
  exact congrArg (fun r => r / Analysis.tripleLog x) (Real.exp_log hp)

/-- At x ≥ exp(50), D ≥ 1 the logarithm z of the power cutoff
satisfies 1 ≤ z ≤ v and the cutoff is positive and at most the
upper height. Use log v ≤ v−1 and the bound for v from the
logarithmic estimate. -/
theorem powerEntrance_range {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    (1 ≤ Analysis.tripleLog x - Real.log (Analysis.tripleLog x) ∧
        Analysis.tripleLog x - Real.log (Analysis.tripleLog x) ≤ Analysis.tripleLog x) ∧
      0 < powerEntrance x ∧ powerEntrance x ≤ phaseHeight x D := by
  have h := phaseTriple_range hx
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h.1)
  have hu := Real.log_nonneg h.1
  exact
    ⟨⟨by linarith only [hl], sub_le_self _ hu⟩, Real.exp_pos _,
      (le_max_right _ _).trans (phaseExp_le_height hx hd (by linarith only [hu, h.1, h.2]))⟩

/-- For z ≥ 1, taking the positive part of z−log(2π)−1
saves at least one in the square. Treat the zero part separately
and compare the positive part with z−1. This absorbs the fixed
terms using the scale D = 32. -/
private theorem power_shift_square {z : ℝ} (hz : 1 ≤ z) :
    max 0 (z - Real.log (2 * Real.pi) - 1) ^ 2 + 1 ≤ z ^ 2 := by
  have hl := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
  have hb : max 0 (z - Real.log (2 * Real.pi) - 1) ≤ z - 1 :=
    max_le (sub_nonneg.mpr hz) (by linarith only [hl])
  linarith only [hz, pow_le_pow_left₀ (le_max_left _ _) hb 2]

/-- For x ≥ exp(50) the initial cost at (log log x)/v plus
1/32 is at most (v−log v)²/(2π). The two numerical terms sum
to 0.15875, below 1/(2π). Keep the negative correction optional
for a short formula at every real base. -/
theorem powerEntrance_cost {x : ℝ} (hx : Real.exp 50 ≤ x) :
    clampedCost (powerEntrance x) + 1 / 32 ≤
      (Analysis.tripleLog x - Real.log (Analysis.tripleLog x)) ^ 2 / (2 * Real.pi) := by
  have h := power_shift_square (powerEntrance_range hx (le_refl 1)).1.1
  have hp := mul_pos zero_lt_two Real.pi_pos
  have hh : 0 ≤ (3 / 2) / max 100 (powerEntrance x) :=
    div_nonneg (by norm_num only) ((by norm_num only : (0 : ℝ) ≤ 100).trans (le_max_left _ _))
  have hd := div_le_div_of_nonneg_right h hp.le
  rw [add_div] at hd
  have hc : (1275 / 10000 : ℝ) + 1 / 32 ≤ 1 / (2 * Real.pi) := by
    rw [le_div_iff₀ hp]
    linarith only [Real.pi_lt_d6]
  rw [clampedCost, show Real.log (powerEntrance x) = _ from Real.log_exp _]
  linarith only [hd, hc, hh]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
