/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadIntegral
public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiHeadSplitRH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OrdinateTailRH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The unsmoothed Chebyshev error from a signed normalized head -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH the inverse-square sum over the nonnegative-real-part
zeros of each contour above a height T ≥ 1000 is at most log T/(πT).
Restrict the full ordinate tail to the finite rectangle. This supplies
the tail estimate without an additional hypothesis on that rectangle. -/
private theorem phase_rect_tail (hRH : RiemannHypothesis) {T : ℝ} (ht : 1000 ≤ T) (m : ℕ) :
    (∑
        ρ ∈
          ((riemannZetaZerosInAnyRectangle (unifiedRectangleLower m)
                    (unifiedTauRectangleUpper 2 m)).filter
                (fun ρ => ¬ρ.re < 0)).filter
            (fun ρ => ¬|ρ.im| ≤ T),
        (riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im| ^ 2) ≤
      Real.log T / (Real.pi * T) := by
  apply le_trans _ (ordinateTail_coarse_of_RH hRH ht)
  apply finite_ordinate_tail_le hRH
  · exact fun _ hρ =>
      (mem_riemannZetaZerosInAnyRectangle_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1).2
  · exact fun _ hρ => not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
  · exact fun _ hρ => lt_of_not_ge (Finset.mem_filter.mp hρ).2

/-- On RH suppose h > 0, 1 < x−h, T ≥ 1000, and √y times the
signed head through T has absolute value at most H throughout
[x−h,x+h]. Bound the unsmoothed ψ error by H plus the width,
tail and elementary terms displayed below. Retain all zeros through T
in the signed head, so no unsigned middle sum remains. -/
theorem psi_le_of_positiveHead (hRH : RiemannHypothesis) {x h T H : ℝ} (ht : 1000 ≤ T) (hh : 0 < h)
    (hx : 1 < x - h)
    (hb : ∀ y ∈ Set.Icc (x - h) (x + h), |Real.sqrt y * positiveZeroHead y T| ≤ H) :
    |Chebyshev.psi x - x| ≤
      h / 2 + Real.log (2 * Real.pi) + H +
        ((x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) / h * (Real.log T / (Real.pi * T)) +
        1 / h := by
  have ht₀ : 0 ≤ T := by linarith only [ht]
  have hl : x - h ≤ x := sub_le_self _ hh.le
  have hr : x ≤ x + h := le_add_of_nonneg_right hh.le
  have ha := zero_lt_one.trans hx
  have hlo := abs_integral_positiveHead hRH ht₀ ha hl (fun y hy => hb y ⟨hy.1, hy.2.trans hr⟩)
  have hhi :=
    abs_integral_positiveHead hRH ht₀ (ha.trans_le hl) hr (fun y hy => hb y ⟨hl.trans hy.1, hy.2⟩)
  rw [sub_sub_cancel] at hlo
  rw [add_sub_cancel_left] at hhi
  have hs := psi_error_retain_head hRH ht₀ le_rfl hh hx (phase_rect_tail hRH ht) hlo hhi
  simpa only [sub_self, mul_zero, add_zero] using hs

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
