/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.EnvelopeTransfer
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.FirstHighPrefix
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch2657
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3100
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3295

/-! # Finite theta margin and the lower tick for the next sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- A positive sharp threshold and a coefficient comparison give the normalized
theta estimate with margin 35/1000. Divide by the positive square root before
subtracting the margin. -/
private theorem theta_margin {v : ℕ} {x : ℝ} (hx : 0 < x) (h : sharpEstimate v x) (hv : v ≠ 0)
    (hc :
      (v : ℝ) / 1000 + 35 / 1000 ≤
        Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi)) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000 := by
  exact ((div_le_iff₀ (Real.sqrt_pos.mpr hx)).2 (h.2 hv)).trans (le_sub_iff_add_le.mpr hc)

/-- On the closed interval [2657, 1000000], the normalized theta error lies at
least 35/1000 below the Lee–Nosal coefficient. Compare the five local thresholds
with lower logarithm ticks at their own left endpoints. -/
theorem theta_margin_million {x : ℝ} (hl : 2657 ≤ x) (hr : x ≤ 1000000) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000 := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num only) hl
  obtain ⟨hs, h₁⟩ := sharpBatch2657 theta_entry.1
  obtain ⟨ht, h₂⟩ := sharpBatch3100 hs
  obtain ⟨hu, h₃⟩ := sharpBatch3295 ht
  have h₄ := (sharpBatch3500 hu).2
  rcases lt_or_ge x 3100 with ha | ha
  · exact
      theta_margin hx (h₁ x hl ha) (by decide)
        (coefficient_from_ticks (n := 2657) (m := 7884) (by decide) hl (by decide +kernel)
          (by norm_num only) (by norm_num only) (by norm_num only))
  rcases lt_or_ge x 3295 with hb | hb
  · exact
      theta_margin hx (h₂ x ha hb) (by decide)
        (coefficient_from_ticks (n := 3100) (m := 8039) (by decide) ha (by decide +kernel)
          (by norm_num only) (by norm_num only) (by norm_num only))
  rcases lt_or_ge x 3500 with hc | hc
  · exact
      theta_margin hx (h₃ x hb hc) (by decide)
        (coefficient_from_ticks (n := 3295) (m := 8100) (by decide) hb (by decide +kernel)
          (by norm_num only) (by norm_num only) (by norm_num only))
  rcases lt_or_ge x 6539 with hd | hd
  · exact
      theta_margin hx (h₄ x hc hd) (by decide)
        (coefficient_from_ticks (n := 3500) (m := 8160) (by decide) hc (by decide +kernel)
          (by norm_num only) (by norm_num only) (by norm_num only))
  exact
    theta_margin hx (sharp_closed_of_2657 hl hr) (by decide)
      (coefficient_from_ticks (n := 6539) (m := 8176) (by decide) hd (by decide +kernel)
        (by norm_num only) (by norm_num only) (by norm_num only))

/-- At one million, recover the lower theta tick from the final valid prefix.
This retains more precision for the next sieve than the absolute error estimate. -/
theorem theta_million_tick : (998484095778466271 : ℝ) / scale ≤ Chebyshev.theta 1000000 := by
  exact sharp_theta_entry (sharp_high prefix3500.1).1

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
