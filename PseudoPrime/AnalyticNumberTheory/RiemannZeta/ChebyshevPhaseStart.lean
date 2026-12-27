/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveLogCutoff
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPhaseLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A logarithmic estimate starting above the short resonances -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x ≥ exp(50) choose the larger of 32 and exp b, with b
given by phaseLogStart at log log log x. This is the lower
endpoint for the phase estimate with a logarithmic weight. -/
noncomputable def phaseLogCutoff (x : ℝ) : ℝ :=
  max 32 (Real.exp (phaseLogStart (Analysis.tripleLog x)))

/-- At x ≥ exp(50) and width function d, measure the weighted
phase maximum on the short base interval of radius √x/8, for
heights from the moving cutoff through 64√x log x. Width zero
chooses the signed prefix. No uniform estimate is built in. -/
noncomputable def psiLogFactor (x : ℝ) (d : ℝ → ℝ) : ℝ :=
  phaseLogPeak x (phaseSpan x 8) (phaseLogCutoff x) (phaseHeight x 8) d

/-- For real x ≥ exp(50) the logarithmic cutoff is in the closed
interval from 32 to 64√x log x. Use b ≤ 5v/2 ≤ (log x)/2, so
the measured factor always ranges over a nonempty set. -/
theorem phaseLogCutoff_range {x : ℝ} (hx : Real.exp 50 ≤ x) :
    32 ≤ phaseLogCutoff x ∧ phaseLogCutoff x ≤ phaseHeight x 8 := by
  have h := phaseTriple_range hx
  have hp := (phaseLogStart_bounds h.1).2
  exact
    ⟨le_max_left _ _, phaseExp_le_height hx (by norm_num only) (by linarith only [hp, h.2, h.1])⟩

/-- Under RH, for every x ≥ exp(50) and every width function,
write v = log log log x and b = v + 3 log v + log(1 + log v).
Then |ψ(x)−x|/√x ≤ b²/(2π) + v² times the measured factor.
Apply the explicit initial cost and the primitive of the weight.
This permits testing a moving lower cutoff without assuming
the factor is bounded on the full ray. -/
theorem psi_le_logFactor (hRH : RiemannHypothesis) {x : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      phaseLogStart (Analysis.tripleLog x) ^ 2 / (2 * Real.pi) +
        psiLogFactor x d * Analysis.tripleLog x ^ 2 := by
  have h := phaseLogCutoff_range hx
  have hc := phaseLogStart_bounds (phaseTriple_range hx).1
  have hs :=
    psi_le_logPeak hRH d hx (by norm_num only : (1 : ℝ) ≤ 8) (by linarith only [phase_log_lower hx])
      h.1 h.2
  exact hs.trans (add_le_add (phaseExp_initial hRH hx hc.1) le_rfl)

/-- On RH for every real x ≥ exp(50) and every width function
the normalized error is at most (25/(8π) plus the measured factor)
times the square of the triple logarithm. Use b ≤ 5v/2 for
a coefficient uniform in the elementary part of the estimate. -/
theorem psi_le_logFactor_const (hRH : RiemannHypothesis) {x : ℝ} (d : ℝ → ℝ)
    (hx : Real.exp 50 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      (25 / (8 * Real.pi) + psiLogFactor x d) * Analysis.tripleLog x ^ 2 := by
  have hv := (phaseTriple_range hx).1
  have hb := phaseLogStart_bounds hv
  have hp := pow_le_pow_left₀ (zero_le_one.trans (hv.trans hb.1)) hb.2 2
  have he := div_le_div_of_nonneg_right hp (mul_nonneg zero_le_two Real.pi_pos.le)
  rw [add_mul]
  apply (psi_le_logFactor hRH d hx).trans
  apply add_le_add _ le_rfl
  exact he.trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
