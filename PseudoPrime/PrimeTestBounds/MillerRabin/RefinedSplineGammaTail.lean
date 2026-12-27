/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Exponential decay of the real Gamma tail integral -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The real gamma kernel on the positive half-line. -/
noncomputable def refinedZetaGammaKernel (y : ℝ) : ℝ :=
  Real.exp (-y / 2) / (1 - Real.exp (-2 * y))

/-- The half-line gamma kernel is nonnegative. -/
theorem refined_zeta_gamma_kernel_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ refinedZetaGammaKernel y := by
  have hd : 0 < 1 - Real.exp (-2 * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]))
  exact div_nonneg (Real.exp_pos _).le hd.le

end PseudoPrime.PrimeTestBounds.MillerRabin
