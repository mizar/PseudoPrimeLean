/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPhaseCorrection
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveLogPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transferring a phase lower bound to both measured peaks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x−h positive, h nonnegative, 0<A≤t≤T and c≥0,
the normalized power peak on RH dominates the absolute phase
at its central base divided by t. Use A^c ≤ t^c. -/
theorem phase_le_powerPeak_center (hRH : RiemannHypothesis) {x h A T c t : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (hh : 0 ≤ h) (ha : 0 < A) (hc : 0 ≤ c) (ht : t ∈ Set.Icc A T) :
    |positivePhaseSum x t| / t ≤ powerPeak x h A T c d := by
  have hy : x ∈ Set.Icc (x - h) (x + h) := ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  rw [powerPeak, Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ha c)]
  refine le_trans ?_ (phase_le_peak hRH d hx ha hc hy ht)
  exact
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le ht.1 hc)
      (div_nonneg (abs_nonneg _) (ha.le.trans ht.1))

/-- For x−h positive, h nonnegative and 32≤A≤t≤T on RH,
the logarithmic peak dominates the central absolute phase divided
by t and its positive weight. Evaluate the defining bound at x. -/
theorem phase_le_logPeak_center (hRH : RiemannHypothesis) {x h A T t : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (hh : 0 ≤ h) (ha : 32 ≤ A) (ht : t ∈ Set.Icc A T) :
    |positivePhaseSum x t| / t / Analysis.phaseLogWeight t ≤ phaseLogPeak x h A T d := by
  have hy : x ∈ Set.Icc (x - h) (x + h) := ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  rw [div_le_iff₀ (Analysis.phaseLogWeight_pos (ha.trans ht.1))]
  exact phase_le_logPeak hRH d hx ha hy ht

/-- On RH for x ≥ exp(50) and powerEntrance x ≤ t ≤ log x,
the measured remainder of the explicit Chebyshev bound dominates
the central phase divided by t, for every choice of widths. The
height 1024√x log x includes the full tested interval. -/
theorem phase_le_psiPowerPeak (hRH : RiemannHypothesis) {x t : ℝ} (d : ℝ → ℝ) (hx : Real.exp 50 ≤ x)
    (ha : powerEntrance x ≤ t) (ht : t ≤ Real.log x) :
    |positivePhaseSum x t| / t ≤ psiPowerPeak x d := by
  have hd : (1 : ℝ) ≤ 32 := by norm_num only
  have hu : 32 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have hh := zero_le_one.trans (phaseSpan_one hx hd hu)
  have hl := zero_lt_one.trans (phaseSpan_left hx hd)
  refine
    phase_le_powerPeak_center hRH d hl hh (powerEntrance_range hx hd).2.1
      (by norm_num only : (0 : ℝ) ≤ 1 / 3) ⟨ha, ht.trans ?_⟩
  rw [phaseHeight]
  exact le_mul_of_one_le_left (by linarith only [hu]) (by linarith only [phase_sqrt_large hx])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
