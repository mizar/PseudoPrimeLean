/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadMaximum
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadNormalize
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadSqueeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An all-real Chebyshev bound with a measured phase maximum -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On RH take x ≥ exp(50), 1 ≤ D ≤ log x, h = √x/D and
T = D²√x log x. If the normalized signed head through T has
magnitude at most B on [x−h,x+h], then |ψ(x)−x|/√x ≤ B + 1/D.
Combine the two integrated heads and the full ordinate tail.
Absorb all changes of normalization in the same width allowance. -/
theorem psi_le_positiveHead (hRH : RiemannHypothesis) {x D B : ℝ} (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x)
    (hb :
      ∀ y ∈ Set.Icc (x - phaseSpan x D) (x + phaseSpan x D),
        |positiveZeroHead y (phaseHeight x D)| ≤ B) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ B + 1 / D := by
  have hp := phaseSpan_left hx hd
  have h :=
    psi_le_of_positiveHead hRH (phaseHeight_large hx hd)
      (zero_lt_one.trans_le (phaseSpan_one hx hd hu)) hp
      (fun y hy =>
        positiveHead_scale hRH hx hd hu ((zero_lt_one.trans hp).trans_le hy.1) hy.2 (hb y hy))
  rw [div_le_iff₀ (Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le hx)), add_mul, mul_comm B,
    div_mul_eq_mul_div, one_mul, ← phaseSpan]
  linarith only [h, phase_elementary_le hx hd hu, phase_tail_le hx hd hu]

/-- Under RH let x ≥ exp(50), 1 ≤ D ≤ log x, 100 ≤ A ≤ D²√x log x
and 0 < c ≤ 1. For every real width function d the normalized error
is at most the explicit initial term, 2/c times the peak scaled
by A^(−c), and 1/D. Use the measured bound at every base in the
smoothing interval, with no unproved estimate on the phase. -/
theorem psi_le_phasePeak (hRH : RiemannHypothesis) {x D A c : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x) (ha : 100 ≤ A) (hat : A ≤ phaseHeight x D) (hc : 0 < c)
    (hc' : c ≤ 1) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      phaseInitial A + 2 * (phasePeak x (phaseSpan x D) A (phaseHeight x D) c d * A ^ (-c) / c) +
        1 / D := by
  apply psi_le_positiveHead hRH hx hd hu
  have hp := zero_lt_one.trans (phaseSpan_left hx hd)
  have hh := zero_le_one.trans (phaseSpan_one hx hd hu)
  exact fun _ hy => positiveHead_le_peak hRH d hp hh ha hat hc hc' hy

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
