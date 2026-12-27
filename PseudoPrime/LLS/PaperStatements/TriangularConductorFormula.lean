/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.InverseMellin
public import PseudoPrime.LLS.PaperStatements.TriangularZeroMassFormula

/-! # Exact conductor coefficient in the alpha-18 triangular zero formula

Reflect the completed logarithmic derivative and integrate the isolated conductor.
The leading coefficient is exactly 36; reflected terms remain to be bounded.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For primitive nonprincipal data with nonprincipal inverse, reflect the
completed logarithmic derivative on the line with real part -1/16. The right
line has real part 17/16 and the exact conductor contribution is log(q).
This is the pointwise decomposition of the alpha-18 left integrand. -/
theorem triangular18_completed_left_reflection {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) (t : ℝ) :
    -logDeriv χ.completedLFunction (((-9 / 16 : ℝ) : ℂ) + Complex.I * t + 1 / 2) =
      Complex.log q + logDeriv χ⁻¹.completedLFunction (((17 / 16 : ℝ) : ℂ) - Complex.I * t) := by
  have hr : 1 ≤ (((17 / 16 : ℝ) : ℂ) - Complex.I * t).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    norm_num only
  have he :=
    AnalyticNumberTheory.DirichletL.completedLogDeriv_functionalEq hp hne
      (AnalyticNumberTheory.DirichletL.completed_ne_zero_of_one_le_re hinv hr)
  have hs :
    (1 : ℂ) - (((17 / 16 : ℝ) : ℂ) - Complex.I * t) =
      (((-9 / 16 : ℝ) : ℂ) + Complex.I * t + 1 / 2) := by
    norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  rw [hs] at he
  exact he

end PseudoPrime.LLS.PaperStatements
