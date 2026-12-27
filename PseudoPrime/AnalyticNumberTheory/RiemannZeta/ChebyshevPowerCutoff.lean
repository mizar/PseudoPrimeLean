/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ClampedZeroCost
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPhaseBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit Chebyshev estimate for any positive splitting height -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- With base x, width h ≥ 0, height range 0 < A ≤ T, exponent
0 < c ≤ 1 and width function d, rescale the maximum by A^(−c).
It measures the gauge divided by t times (t/A)^c. The definition
retains both the direct and the moving-window choices. -/
noncomputable def powerPeak (x h A T c : ℝ) (d : ℝ → ℝ) : ℝ :=
  phasePeak x h A T c d * A ^ (-c)

/-- On RH take x−h > 0, h ≥ 0, 0 < A ≤ T and 0 < c ≤ 1.
For all y in the base interval the normalized signed head through T
is at most the elementary clamped cost plus 2/c times the rescaled
peak. Use the full integral above A and cancel the terminal value. -/
theorem positiveHead_le_powerPeak (hRH : RiemannHypothesis) {x h A T c y : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (hh : 0 ≤ h) (ha : 0 < A) (hat : A ≤ T) (hc : 0 < c) (hc' : c ≤ 1)
    (hy : y ∈ Set.Icc (x - h) (x + h)) :
    |positiveZeroHead y T| ≤ clampedCost A + 2 / c * powerPeak x h A T c d := by
  have hb := phasePeak_nonneg hRH d hx hh ha hat hc.le
  have h₁ :=
    (positiveHead_clamped_le hRH (hx.trans_le hy.1) ha).trans (reciprocal_le_clampedCost hRH ha)
  have h₂ :=
    Analysis.abs_height_tail_le ha hat hb hc hc' (integrable_positivePhaseSum y ha hat)
      (fun _ ht => phase_le_peak_power hRH d hx ha hc.le hy ht)
  rw [positiveHead_abel y ha hat]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), powerPeak, div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ zero_le_two)

/-- Under RH let x ≥ exp(50), 1 ≤ D ≤ log x, h = √x/D and
T = D²√x log x. For any 0 < A ≤ T and 0 < c ≤ 1 the normalized
error is at most the clamped cost at A plus 1/D and 2/c times
the rescaled peak. Apply the signed head bound on both intervals,
without requiring a uniform estimate of the peak. -/
theorem psi_le_powerPeak (hRH : RiemannHypothesis) {x D A c : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x) (ha : 0 < A) (hat : A ≤ phaseHeight x D) (hc : 0 < c)
    (hc' : c ≤ 1) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      clampedCost A + 1 / D + 2 / c * powerPeak x (phaseSpan x D) A (phaseHeight x D) c d := by
  rw [add_right_comm _ (1 / D)]
  apply psi_le_positiveHead hRH hx hd hu
  have hp := zero_lt_one.trans (phaseSpan_left hx hd)
  have hh := zero_le_one.trans (phaseSpan_one hx hd hu)
  exact fun _ hy => positiveHead_le_powerPeak hRH d hp hh ha hat hc hc' hy

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
