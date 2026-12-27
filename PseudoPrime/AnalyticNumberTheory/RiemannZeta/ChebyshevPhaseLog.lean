/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseEntrance
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveLogPeak
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPhaseBound
public import PseudoPrime.Analysis.IteratedLogIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit triple logarithm times a measured coefficient -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH take x−h > 0, h ≥ 0, 32 ≤ A ≤ T, log T ≥ 25.
For all y between x−h and x+h the head through T is bounded by
the clamped reciprocal sum through A plus the measured logarithmic
peak times (log log log T)². Use the exact primitive and absorb
the terminal contribution with its lower endpoint. -/
theorem positiveHead_le_logPeak (hRH : RiemannHypothesis) {x h A T y : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (hh : 0 ≤ h) (ha : 32 ≤ A) (hat : A ≤ T) (ht : 25 ≤ Real.log T)
    (hy : y ∈ Set.Icc (x - h) (x + h)) :
    |positiveZeroHead y T| ≤
      zeroReciprocalSum A - zeroCount A / A +
        phaseLogPeak x h A T d * Analysis.tripleLog T ^ 2 := by
  have hp : 0 < A := by linarith only [ha]
  have hk := phaseLogPeak_nonneg hRH d hx hh ha hat
  have he :=
    Analysis.abs_phaseLog_tail ha hat ht hk (integrable_positivePhaseSum y hp hat)
      (fun _ h' => phase_le_logPeak hRH d hx ha hy h')
  rw [positiveHead_abel y hp hat]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact add_le_add (positiveHead_clamped_le hRH (hx.trans_le hy.1) hp) he

/-- Under RH take x ≥ exp(50), 1 ≤ D ≤ log x, T = D²√x log x,
32 ≤ A ≤ T. At any prescribed widths the normalized ψ error is at most
the clamped initial term plus 1/D and the measured logarithmic peak
times (log log log x)². Apply the bound on the entire base interval,
then use monotonicity of the squared triple logarithm. -/
theorem psi_le_logPeak (hRH : RiemannHypothesis) {x D A : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x)
    (hd : 1 ≤ D) (hu : D ≤ Real.log x) (ha : 32 ≤ A) (hat : A ≤ phaseHeight x D) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      zeroReciprocalSum A - zeroCount A / A + 1 / D +
        phaseLogPeak x (phaseSpan x D) A (phaseHeight x D) d * Analysis.tripleLog x ^ 2 := by
  rw [add_right_comm _ (1 / D)]
  apply psi_le_positiveHead hRH hx hd hu
  have h₁ := zero_lt_one.trans (phaseSpan_left hx hd)
  have h₂ := zero_le_one.trans (phaseSpan_one hx hd hu)
  have hk := phaseLogPeak_nonneg hRH d h₁ h₂ ha hat
  intro y hy
  have ht := (phaseEntrance_range hx hd).2
  exact
    (positiveHead_le_logPeak hRH d h₁ h₂ ha hat ht hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (phaseHeight_tripleLog_le hx hd hu) hk))

/-- For x ≥ exp(50), take h = √x/8, T = 64√x log x and
A = max(32,log log x). The coefficient is the measured peak on
these two intervals. Width zero uses the actual signed phase.
This is a function of x and the chosen widths, not a fixed bound. -/
noncomputable def psiPhaseFactor (x : ℝ) (d : ℝ → ℝ) : ℝ :=
  phaseLogPeak x (phaseSpan x 8) (phaseEntrance x) (phaseHeight x 8) d

/-- Under RH for every real x ≥ exp(50) and any width function,
the normalized ψ error is at most (1/(2π) + ψ phase factor)
times (log log log x)². Use the certified clamped cost at 32 or
the moving lower cutoff at log log x. The factor is measured, so
a uniform upper bound on it remains a separate analytic question. -/
theorem psi_le_phaseFactor (hRH : RiemannHypothesis) {x : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      (1 / (2 * Real.pi) + psiPhaseFactor x d) * Analysis.tripleLog x ^ 2 := by
  have hd : (1 : ℝ) ≤ 8 := by norm_num only
  have hu : 8 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have ha : 32 ≤ phaseEntrance x := le_max_left _ _
  have hs := psi_le_logPeak hRH d hx hd hu ha (phaseEntrance_range hx hd).1
  rw [psiPhaseFactor, add_mul, div_mul_eq_mul_div, one_mul]
  exact hs.trans (add_le_add (phaseEntrance_le hRH hx (le_refl 8)) le_rfl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
