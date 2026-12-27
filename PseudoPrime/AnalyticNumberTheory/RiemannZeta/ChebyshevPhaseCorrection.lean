/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePowerEntrance
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPowerCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The second logarithmic term and the measured remainder -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At real x ≥ exp(50), use radius √x/32, splitting height
(log log x)/v with v = log log log x, terminal height 1024√x log x,
and exponent 1/3. The measured term is the peak of (t/A)^(1/3)
times the phase gauge divided by t, with arbitrary widths d. -/
noncomputable def psiPowerPeak (x : ℝ) (d : ℝ → ℝ) : ℝ :=
  powerPeak x (phaseSpan x 32) (powerEntrance x) (phaseHeight x 32) (1 / 3) d

/-- Under RH at x ≥ exp(50) the normalized error is at most
(v−log v)²/(2π) plus six times the measured peak, for v = log log log x.
Use the splitting height (log log x)/v and absorb 1/32 into the
shifted square. A bound for the measured term is still needed
to deduce a growth estimate on an unbounded ray. -/
theorem psi_le_power_correction (hRH : RiemannHypothesis) {x : ℝ} (d : ℝ → ℝ)
    (hx : Real.exp 50 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      (Analysis.tripleLog x - Real.log (Analysis.tripleLog x)) ^ 2 / (2 * Real.pi) +
        6 * psiPowerPeak x d := by
  have hd : (1 : ℝ) ≤ 32 := by norm_num only
  have hu : 32 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have hp := (powerEntrance_range hx hd).2
  have hs :=
    psi_le_powerPeak hRH d hx hd hu hp.1 hp.2 (by norm_num only : (0 : ℝ) < 1 / 3)
      (by norm_num only)
  rw [show (2 : ℝ) / (1 / 3) = 6 by norm_num only] at hs
  exact hs.trans (add_le_add (powerEntrance_cost hx) le_rfl)

/-- For x ≥ exp(50) on RH the normalized error is at most
v²/(2π) plus six times the measured power peak. Drop the negative
second term from the elementary part using 1 ≤ v−log v ≤ v.
This version compares directly with the logarithmic peak. -/
theorem psi_le_power_triple (hRH : RiemannHypothesis) {x : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Analysis.tripleLog x ^ 2 / (2 * Real.pi) + 6 * psiPowerPeak x d := by
  have h := (powerEntrance_range hx (le_refl 1)).1
  have hs := pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 2
  exact
    (psi_le_power_correction hRH d hx).trans
      (add_le_add (div_le_div_of_nonneg_right hs (mul_nonneg zero_le_two Real.pi_pos.le)) le_rfl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
