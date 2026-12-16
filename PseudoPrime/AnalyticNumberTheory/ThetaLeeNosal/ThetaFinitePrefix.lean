/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaLowerMillion
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaBand6
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaBand7
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaBand8
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaBand9

/-! # Unconditional lower theta estimate through 42488128 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- On the four packed bands use the integer coverage coefficient determined
by the left boundary. Carry the exact exit tick to the next band. -/
private theorem packed_margin {x : ℝ} (hx : 1000000 ≤ x) (hy : x ≤ 42488128) :
    thetaLowerMargin x := by
  obtain ⟨h₆, g₆⟩ := band6 million_tick_le
  rcases le_total x 3007040 with ha | ha
  · exact margin_of_six hx (g₆ x hx ha)
  obtain ⟨h₇, g₇⟩ := band7 h₆
  rcases le_total x 8012352 with hb | hb
  · exact
      margin_of_tick (n := 3000000) (m := 14914) (by decide)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [ha])
        (g₇ x ha hb) (by decide +kernel) (by norm_num only) (by norm_num only)
  obtain ⟨h₈, g₈⟩ := band8 h₇
  rcases le_total x 20005440 with hc | hc
  · exact
      margin_of_tick (n := 8000000) (m := 15894) (by decide)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [hb])
        (g₈ x hb hc) (by decide +kernel) (by norm_num only) (by norm_num only)
  exact
    margin_of_tick (n := 20000000) (m := 16811) (by decide)
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hc])
      ((band9 h₈).2 x hc hy) (by decide +kernel) (by norm_num only) (by norm_num only)

/-- The lower theta error for real x from 2657 through 42488128 is at most
the Lee–Nosal coefficient minus 35/1000. Use the sharp joint certificate on
the closed initial interval and the four packed bands beyond one million. -/
theorem theta_lower_margin_finite {x : ℝ} (hx : 2657 ≤ x) (hy : x ≤ 42488128) :
    thetaLowerMargin x := by
  rcases le_total x 1000000 with h | h
  · exact lower_margin_million hx h
  · exact packed_margin h hy

/-- Restrict the improved finite estimate to the former endpoint and drop
the margin. This keeps the unconditional lower bound through 42488064. -/
theorem theta_lower_2657_42488064 {x : ℝ} (hx : 2657 ≤ x) (hy : x ≤ 42488064) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (theta_lower_margin_finite hx (hy.trans (by norm_num only))).weaken

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
