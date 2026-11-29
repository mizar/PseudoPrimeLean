/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt81Million
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRecoveryWindow

/-! # Square recovery with the million-range Chebyshev estimate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a subinterval of [17, 1000000], the certified square-root psi error
bounds a weighted Mangoldt sum from below for a decreasing differentiable
weight vanishing at the upper endpoint. Abel summation retains the lower
endpoint atom in psi and excludes it from the sum. -/
theorem square_recovery_abel_lower {a b : ℝ} (ha : 17 ≤ a) (hab : a ≤ b) (hb : b ≤ 1000000)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hd : ContinuousOn (deriv f) (Set.Icc a b)) (hneg : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hfa : 0 ≤ f a) (hfb : f b = 0) :
    -(f a * (a + 81 / 100 * Real.sqrt a)) -
        (∫ t in a..b, deriv f t * (t - 81 / 100 * Real.sqrt t)) ≤
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * ArithmeticFunction.vonMangoldt k := by
  apply
    square_recovery_abel_core ((by norm_num only : (0 : ℝ) ≤ 17).trans ha) hab _ hf hd hneg hfa hfb
  intro t ht
  exact
    (div_le_iff₀
          (Real.sqrt_pos.mpr ((by norm_num only : (0 : ℝ) < 17).trans_le (ha.trans ht.1)))).mp
      (AnalyticNumberTheory.Arithmetic.psi81_million (ha.trans ht.1) (ht.2.trans hb))

end PseudoPrime.PrimeTestBounds.MillerRabin
