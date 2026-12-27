/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroMeanBound
public import PseudoPrime.Analysis.CenteredMeanSquare
public import PseudoPrime.Analysis.LogMeanScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Minimum size of the normalized centered mean bound -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For L ≥ 50, the lower bound for the unnormalized mass is at
least 1.1025. Bound the subtracted term by 2.3 before squaring. -/
private theorem mass_numeric {L : ℝ} (hL : 50 ≤ L) :
    441 / 400 ≤ 49 / 100 * (19 / 5 - 115 / L) ^ 2 := by
  have h : 115 / L ≤ 23 / 10 := by
    rw [div_le_iff₀ (by linarith only [hL] : 0 < L)]
    linarith only [hL]
  have hm : 3 / 2 ≤ 19 / 5 - 115 / L := by linarith only [h]
  linarith only [pow_le_pow_left₀ (by linarith only) hm 2]

/-- For L positive and W at least 1.1025, the quantity
0.3711 L² sqrt(W/L³) is at least 0.389 sqrt(L). Compare squares
after writing L⁴ = L times L³. This bound concerns the majorant
itself and does not assert a lower bound for the target error. -/
private theorem mass_scale_numeric {W L : ℝ} (hp : 0 < L) (hw : 441 / 400 ≤ W) :
    389 / 1000 * Real.sqrt L ≤ 3711 / 10000 * L ^ 2 * Real.sqrt (W / L ^ 3) := by
  have hw' : 0 ≤ W / L ^ 3 := div_nonneg (by linarith only [hw]) (pow_nonneg hp.le 3)
  have h := mul_div_cancel₀ W (pow_ne_zero 3 hp.ne')
  apply
    le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by linarith only) (sq_nonneg _)) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hw']
  nlinarith only [congrArg (L * ·) h, mul_le_mul_of_nonneg_left hw hp.le, hp]

/-- Under RH let L ≥ 50, T = exp(L/2), 0 < r ≤ 1/2, and let the
original interval and weight have (a,c) = (0,3/2) or (2,0).
For every locally interval integrable complex function f with the
specified common residue estimate at each isolated low zero, the term
0.3711 L² sqrt(W/L³) in the upper bound is at least 0.389 sqrt(L).
Use the disjoint interval result on [a−r,T+r], then rescale.
This quantifies the limitation of the fixed shift argument. -/
theorem low_centeredMass_scale (hRH : RiemannHypothesis) {f : ℝ → ℂ} {a T L r c : ℝ} (hL : 50 ≤ L)
    (hT : T = Real.exp (L / 2)) (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hac : (a = 0 ∧ c = 3 / 2) ∨ (a = 2 ∧ c = 0))
    (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (h : ∀ y, IsolatedLowZero y → HasLowShiftResidue f L y) :
    389 / 1000 * Real.sqrt L ≤
      3711 / 10000 * L ^ 2 * Real.sqrt (Analysis.centeredMass r c a T f / L ^ 3) := by
  have hh : 0 ≤ c ∧ a - r ≤ 12 ∧ 0 ≤ c + (a - r) := by
    rcases hac with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact ⟨by linarith only [h₂], by linarith only [h₁, hr], by linarith only [h₁, h₂, hr']⟩
  have hb : 100 ≤ T + r := by linarith only [hT, hr, Analysis.exp_half_lower hL]
  apply mass_scale_numeric (by linarith only [hL])
  exact (mass_numeric hL).trans (low_mean_mass hRH hL hr hr' hh.1 hh.2.1 hb hh.2.2 hf h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
