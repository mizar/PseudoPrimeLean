/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroConjugateSum

/-! # Critical-line enumerations of positive zeta zeros -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- An injective ordinate map gives an injective map to its critical-line
points. Taking imaginary parts transfers equality back to the ordinates. -/
theorem critical_points_injective {n : ℕ} (g : Fin n → ℝ) (hg : Function.Injective g) :
    Function.Injective (fun i ↦ ((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) := by
  intro i j h
  apply hg
  have him := congrArg Complex.im h
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using him

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
