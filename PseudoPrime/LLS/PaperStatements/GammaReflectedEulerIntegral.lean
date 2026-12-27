/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.General.WeightedDirichletIntegrals
public import PseudoPrime.Analysis.IntegralSeries

/-! # Reflected Euler integrals and the completed Gamma remainder -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

open PseudoPrime.AnalyticNumberTheory.DirichletL in
/-- For a positive level and any real height, the negative ordinary logarithmic
derivative on the reflected line equals its absolutely convergent Mangoldt Euler
series. Specialize the Dirichlet-series identity at real part 17/16. This supplies
the ordinary L-function form of the contour bound. -/
theorem gamma_reflected_ordinary_eq_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -logDeriv χ.LFunction (((17 / 16 : ℝ) : ℂ) + Complex.I * (-t : ℝ)) =
      LSeries ((fun n : ℕ ↦ χ n) * (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)))
        (((17 / 16 : ℝ) : ℂ) + Complex.I * (-t : ℝ)) := by
  have hs : 1 < (((17 / 16 : ℝ) : ℂ) + Complex.I * (-t : ℝ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    norm_num only
  have h := LSeries_mangoldt_eq_neg_logDeriv χ hs
  simpa only [logDeriv, Pi.div_apply, Pi.mul_def, neg_div] using h.symm

end PseudoPrime.LLS.PaperStatements
