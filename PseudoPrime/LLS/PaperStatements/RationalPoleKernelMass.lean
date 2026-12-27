/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CauchyPowerIntegrals
public import PseudoPrime.LLS.PaperStatements.RationalPoleKernel
public import PseudoPrime.LLS.PaperStatements.MellinKernelForwardTransform

/-! # Actual masses and principal endpoint values for rational-pole kernels -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- The actual rational-pole function at 1/2 has real value
2a exp(c)/(1+a)^(2m). Evaluate the complex exponent and real denominator.
This identifies the principal endpoint in the conductor comparison. -/
theorem rationalPole_half_value (m : ℕ) {a c : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (ha1 : a < 1) :
    ((rationalPoleMellinKernel m a c hm ha ha1).function (1 / 2)).re =
      2 * a * Real.exp c / (1 + a) ^ (2 * m) := by
  change (Analysis.rationalPoleFunction m a c (1 / 2)).re = _
  unfold Analysis.rationalPoleFunction
  rw [show 2 * (c : ℂ) * (1 / 2) = (c : ℂ) by ring,
    show 1 + 2 * (a : ℂ) * (1 / 2) = 1 + (a : ℂ) by ring]
  have he :
    ((2 * a : ℝ) : ℂ) * Complex.exp (c : ℂ) / (1 + (a : ℂ)) ^ (2 * m) =
      (2 * a * Real.exp c / (1 + a) ^ (2 * m) : ℝ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_exp]
  rw [he, Complex.ofReal_re]

/-- For positive u, the actual admissible rational-pole kernel has the stated
real profile as its transform. Apply the proved inverse formula on the line zero,
which lies right of the pole. This connects profile calculations to the actual kernel. -/
theorem rationalPole_transform (m : ℕ) {a c u : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 < u) :
    (rationalPoleMellinKernel m a c hm ha ha1).transform u =
      (Analysis.rationalPoleProfile m a c u : ℂ) := by
  exact
    Analysis.inverseMellin_rationalPole hm ha
      (by simpa only [zero_add] using inv_pos.mpr (mul_pos (by norm_num only) ha)) hu c

end PseudoPrime.LLS.PaperStatements
