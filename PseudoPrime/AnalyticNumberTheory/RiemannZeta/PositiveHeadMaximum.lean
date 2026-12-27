/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseMaximum
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A measured bound for the positive head -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH suppose x−h > 0, h ≥ 0, 0 < A ≤ T, c ≥ 0.
The phase peak is nonnegative for every width function d.
Evaluate the bound for the absolute prefix at y = x and t = A
instead of requiring the supremum to be attained. -/
theorem phasePeak_nonneg (hRH : RiemannHypothesis) {x h A T c : ℝ} (d : ℝ → ℝ) (hx : 0 < x - h)
    (hh : 0 ≤ h) (ha : 0 < A) (hat : A ≤ T) (hc : 0 ≤ c) : 0 ≤ phasePeak x h A T c d := by
  have hy : x ∈ Set.Icc (x - h) (x + h) := ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  have h₀ := phase_le_peak hRH d hx ha hc hy (show A ∈ Set.Icc A T from ⟨le_rfl, hat⟩)
  exact (mul_nonneg (div_nonneg (abs_nonneg _) ha.le) (Real.rpow_nonneg ha.le c)).trans h₀

/-- For x−h > 0, h ≥ 0, 100 ≤ A ≤ T, and 0 < c ≤ 1 on RH, every
base y in [x−h,x+h] has signed head at T bounded by the clamped
initial term plus twice the measured peak times A^(−c)/c.
The width may vary with the height. The peak supplies the full
power bound, without any cancellation hypothesis. -/
theorem positiveHead_le_peak (hRH : RiemannHypothesis) {x h A T c y : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (hh : 0 ≤ h) (ha : 100 ≤ A) (hat : A ≤ T) (hc : 0 < c) (hc' : c ≤ 1)
    (hy : y ∈ Set.Icc (x - h) (x + h)) :
    |positiveZeroHead y T| ≤ phaseInitial A + 2 * (phasePeak x h A T c d * A ^ (-c) / c) := by
  have hp : 0 < A := by linarith only [ha]
  have hb := phasePeak_nonneg hRH d hx hh hp hat hc.le
  exact
    positiveHead_le_of_phase hRH (hx.trans_le hy.1) ha hat hb hc hc'
      (fun _ ht => phase_le_peak_power hRH d hx hp hc.le hy ht)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
