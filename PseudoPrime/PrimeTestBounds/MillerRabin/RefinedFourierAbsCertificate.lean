/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock

/-! # Interpreting the numerical Fourier certificate -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two checked integer sums imply the quantitative Fourier decay bound
for the full refined spline correlation. -/
theorem refined_correlation_decay_of_abs_totals
    (h : refinedAbsBlock 0 0 289280 = (2031646622117462, 69277178218611558302, 0)) :
    ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) := by
  have he := refined_abs_block_eq 0 289280
  rw [refined_spline_start_zero, h] at he
  simp only [Nat.zero_add] at he
  have hv : refinedSplineVariation = 2031646622117462 := by
    unfold refinedSplineVariation
    have hV := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.1) he
    dsimp only at hV
    exact hV.symm
  have ha : refinedSplineAbsHeights = 69277178218611558302 := by
    unfold refinedSplineAbsHeights
    have hA := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) he
    dsimp only at hA
    exact hA.symm
  apply refined_correlation_decay_of_bounds
  · intro t
    refine (refined_fourier_le_abs_heights t).trans ?_
    rw [ha]
    norm_num only
  · intro t
    refine (refined_fourier_le_variation t).trans ?_
    rw [hv]
    norm_num only

end PseudoPrime.PrimeTestBounds.MillerRabin
