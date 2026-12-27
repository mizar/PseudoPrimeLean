/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseEntrance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A moving lower cutoff for logarithmic cancellation -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At v = log log log x the chosen logarithm b is v + 3 log v
plus log(1 + log v). Thus exp b is log log x times v³(1 + log v).
For x ≥ exp(50) it delays the start of the logarithmic estimate
while keeping the leading cost on the scale of v². -/
noncomputable def phaseLogStart (v : ℝ) : ℝ :=
  v + 3 * Real.log v + Real.log (1 + Real.log v)

/-- If v ≥ 1 then v ≤ b ≤ 5v/2. Use the tangent bound
log v ≤ v/e and log(1 + log v) ≤ log v. These bounds give
an elementary constant at every allowed real base. -/
theorem phaseLogStart_bounds {v : ℝ} (hv : 1 ≤ v) :
    v ≤ phaseLogStart v ∧ phaseLogStart v ≤ 5 / 2 * v := by
  have hp := zero_lt_one.trans_le hv
  have hn := Real.log_nonneg hv
  have he := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos 1))
  rw [Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp] at he
  have hl : v / Real.exp 1 ≤ 3 / 8 * v := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le hp.le, hp]
  have h : 1 ≤ 1 + Real.log v := le_add_of_nonneg_right hn
  rw [phaseLogStart]
  exact
    ⟨by linarith only [hn, Real.log_nonneg h], by
      linarith only [he, hl, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)]⟩

/-- At x ≥ exp(50) the triple logarithm lies between 1 and
(log x)/12. For the upper bound expand the logarithm of the
existing height at D = log x. This controls the moving cutoff. -/
theorem phaseTriple_range {x : ℝ} (hx : Real.exp 50 ≤ x) :
    1 ≤ Analysis.tripleLog x ∧ Analysis.tripleLog x ≤ Real.log x / 12 := by
  have hl := phase_log_lower hx
  have hp : 0 < Real.log x := by linarith only [hl]
  have hs := (Real.exp_pos _).trans_le hx
  have hh := log_phaseHeight_le hx (show 1 ≤ Real.log x by linarith only [hl]) le_rfl
  rw [phaseHeight, Real.log_mul (mul_pos (sq_pos_of_pos hp) (Real.sqrt_pos.mpr hs)).ne' hp.ne',
    Real.log_mul (sq_pos_of_pos hp).ne' (Real.sqrt_pos.mpr hs).ne', Real.log_pow, Nat.cast_ofNat,
    Real.log_sqrt hs.le] at hh
  rw [Analysis.tripleLog]
  have he :=
    Real.log_le_sub_one_of_pos
      (Analysis.phase_logs_pos (show 32 ≤ Real.log x by linarith only [hl])).1
  exact ⟨by linarith only [Analysis.log_log_lower_50 hl], by linarith only [he, hh]⟩

/-- For x ≥ exp(50) and 1 ≤ D the lower cutoff max(32,exp b)
does not exceed the height D²√x log x whenever b ≤ (log x)/2.
Compare exp b with √x and then use the two factors ≥ 1. -/
theorem phaseExp_le_height {x D b : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D)
    (hb : b ≤ Real.log x / 2) : max 32 (Real.exp b) ≤ phaseHeight x D := by
  have ht : 1 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have hs := Real.exp_le_exp.mpr hb
  rw [Real.exp_half, Real.exp_log ((Real.exp_pos _).trans_le hx)] at hs
  have h : Real.sqrt x ≤ D ^ 2 * Real.sqrt x :=
    le_mul_of_one_le_left (Real.sqrt_nonneg x) (one_le_pow₀ hd)
  exact
    max_le (by linarith only [phaseHeight_large hx hd])
      ((hs.trans h).trans
        (le_mul_of_one_le_right (mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg x)) ht))

/-- Under RH at x ≥ exp(50), for b ≥ log log log x the clamped
cost through A = max(32,exp b) plus 1/8 is at most b²/(2π).
Apply the previous entrance bound at the auxiliary real base
exp(exp(exp b)), eliminating that base before evaluating the cost. -/
theorem phaseExp_initial (hRH : RiemannHypothesis) {x b : ℝ} (hx : Real.exp 50 ≤ x)
    (hb : Analysis.tripleLog x ≤ b) :
    zeroReciprocalSum (max 32 (Real.exp b)) -
          zeroCount (max 32 (Real.exp b)) / max 32 (Real.exp b) +
        1 / 8 ≤
      b ^ 2 / (2 * Real.pi) := by
  have hl := phase_log_lower hx
  have hp := Analysis.phase_logs_pos (show 32 ≤ Real.log x by linarith only [hl])
  have he := (Real.log_le_iff_le_exp hp.1).mp (show Real.log (Real.log (Real.log x)) ≤ b from hb)
  have hd := (Real.log_le_iff_le_exp (by linarith only [hl] : 0 < Real.log x)).mp he
  have h := phaseEntrance_le hRH (Real.exp_le_exp.mpr (hl.trans hd)) (le_refl 8)
  simp only [phaseEntrance, Analysis.tripleLog, Real.log_exp] at h
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
