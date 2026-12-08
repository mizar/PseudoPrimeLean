/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PrecisePhaseArithmetic
import PseudoPrime.Analysis.PreciseLogBounds
import PseudoPrime.Analysis.RoundedLogInterval

/-! # Uniform precision of the low-zero phase logarithm -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rounded phase argument is in the closed interval from two to sixteen
at heights from 14 to 100. The rational pi input leaves more than one tick
of room at the lower endpoint. -/
private theorem precise_phase_argument_mem {t : ℚ} (ht₀ : 14 ≤ t) (ht₁ : t ≤ 100) :
    2 ≤ endpointPreciseArgument t ∧ endpointPreciseArgument t ≤ 16 := by
  let x := t / (2 * endpointPi)
  have hpos : 0 < 2 * endpointPi := by norm_num only [endpointPi]
  have hlo := div_le_div_of_nonneg_right ht₀ hpos.le
  have hhi := div_le_div_of_nonneg_right ht₁ hpos.le
  have hfloor := Analysis.rational_grid_floor_le (G := 10 ^ 12) (by decide) x
  have herr := (abs_le.mp (Analysis.rationalGridFloor_error (G := 10 ^ 12) (by decide) x)).2
  change (14 : ℚ) / (2 * endpointPi) ≤ x at hlo
  change x ≤ (100 : ℚ) / (2 * endpointPi) at hhi
  change 2 ≤ Analysis.rationalGridFloor (10 ^ 12) x ∧ Analysis.rationalGridFloor (10 ^ 12) x ≤ 16
  norm_num only [endpointPi, Nat.cast_pow, Nat.cast_ofNat] at hlo hhi herr
  change
    2 ≤ Analysis.rationalGridFloor 1000000000000 x ∧ Analysis.rationalGridFloor 1000000000000 x ≤ 16
  change Analysis.rationalGridFloor 1000000000000 x ≤ x at hfloor
  exact ⟨by linarith only [hlo, herr], by linarith only [hhi, hfloor]⟩

/-- Reducing by any of the three phase scales produces a displacement between
zero and one half, and requires no more than four binary shifts. -/
private theorem precise_phase_displacement {q : ℚ} (hq₀ : 2 ≤ q) (hq₁ : q ≤ 16) :
    let j := endpointPhaseScale q
    0 ≤ 1 - q / 2 ^ j ∧ 1 - q / 2 ^ j ≤ 1 / 2 ∧ (j : ℚ) ≤ 4 := by
  by_cases h₄ : q ≤ 4
  · simp only [endpointPhaseScale, ite_eq_left h₄]
    norm_num only
    exact ⟨by linarith only [h₄], by linarith only [hq₀], True.intro⟩
  · by_cases h₈ : q ≤ 8
    · simp only [endpointPhaseScale, ite_eq_right h₄, ite_eq_left h₈]
      norm_num only
      exact ⟨by linarith only [h₈], by linarith only [lt_of_not_ge h₄], True.intro⟩
    · simp only [endpointPhaseScale, ite_eq_right h₄, ite_eq_right h₈]
      norm_num only
      exact ⟨by linarith only [hq₁], by linarith only [lt_of_not_ge h₈], True.intro⟩

/-- The existing phase checker succeeds throughout the closed height interval
from 14 to 100. Its logarithm uses the unchanged rounded argument and formula,
with precision certified from the reduced range and grid spacing. -/
theorem endpoint_precise_phase_uniform {t : ℚ} (ht₀ : 14 ≤ t) (ht₁ : t ≤ 100) :
    endpointPrecisePhaseCheck t = true := by
  obtain ⟨hq₀, hq₁⟩ := precise_phase_argument_mem ht₀ ht₁
  obtain ⟨hx₀, hx₁, hj⟩ := precise_phase_displacement hq₀ hq₁
  exact
    Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨hq₀, hq₁⟩,
        Analysis.rounded_precise_log_check (lt_of_lt_of_le (by norm_num only) hq₀)
          (hj.trans (by norm_num only)) hx₀ hx₁⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
