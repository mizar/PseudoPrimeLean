/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase

/-! # Derivatives of critical-line phase terms -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A constant multiple of a real-frequency exponential divided by a
constant has the displayed real derivative. This supplies both derivatives
of each term in the finite critical-line phase sum. -/
theorem hasDerivAt_re_phase_term (g v : ℝ) (c d : ℂ) :
    HasDerivAt (fun v : ℝ ↦ (c * Complex.exp (((g * v : ℝ) : ℂ) * Complex.I) / d).re)
      ((c * ((g : ℂ) * Complex.I) * Complex.exp (((g * v : ℝ) : ℂ) * Complex.I) / d).re) v := by
  have he :
    HasDerivAt (fun v : ℝ ↦ Complex.exp (((g * v : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((g * v : ℝ) : ℂ) * Complex.I) * ((g : ℂ) * Complex.I)) v := by
    have h := (((hasDerivAt_id (v : ℂ)).mul_const ((g : ℂ) * Complex.I)).cexp).comp_ofReal
    convert h using 1
    · funext u
      congr 1
      simp only [Complex.ofReal_mul, id_eq]
      ring
    · simp only [Complex.ofReal_mul, id_eq, one_mul]
      congr 2
      ring
  have h := (he.const_mul c).div_const d
  have h' := (hasDerivAt_const v Complex.reCLM).clm_apply h
  convert h' using 1
  · rfl
  · simp only [zero_apply, zero_add, Complex.reCLM_apply]
    congr 1
    ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
