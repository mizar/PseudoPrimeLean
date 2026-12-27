/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhaseDerivative
import PseudoPrime.Analysis.SecondDerivativeInterpolation

/-! # Interpolation of signed zero terms in the ordinate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The complex signed zero term as a function of ordinate and fixed log height. -/
@[expose]
noncomputable def ordinatePhase (v g : ℝ) : ℂ :=
  Complex.exp (Complex.I * (v : ℂ) * (g : ℂ)) / (((1 / 2 : ℝ) : ℂ) + Complex.I * (g : ℂ))

/-- The critical-line denominator has real part one half and is nonzero. -/
theorem ordinateDen_ne (g : ℝ) : (((1 / 2 : ℝ) : ℂ) + Complex.I * (g : ℂ)) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hr
  norm_num only at hr

/-- Twice the real part of the complex zero term. -/
@[expose]
noncomputable def ordinateTerm (v g : ℝ) : ℝ :=
  2 * (ordinatePhase v g).re

/-- The signed head is the sum of the real ordinate terms. -/
theorem zeroHeadPhase_eq_sum_terms {n : ℕ} (g : Fin n → ℝ) (v : ℝ) :
    zeroHeadPhase g v = ∑ i, ordinateTerm v (g i) := by
  simp only [zeroHeadPhase, ordinateTerm, ordinatePhase, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (((g i * v : ℝ) : ℂ) * Complex.I) = Complex.I * (v : ℂ) * (g i : ℂ) := by
    rw [Complex.ofReal_mul]
    ring
  have hd :
    (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = (((1 / 2 : ℝ) : ℂ) + Complex.I * (g i : ℂ)) := by
    ring
  rw [he, hd]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
