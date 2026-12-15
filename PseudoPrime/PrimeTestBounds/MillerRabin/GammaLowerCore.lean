/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterGammaFirstNumerics

/-! # First-pole Gamma bounds from scalar estimates -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified exponential endpoints give a lower bound for the first Gamma correction.
The nonnegative fifth-moment bound and the interval estimate justify their product. -/
public theorem gamma_lower_of_bounds {a z b E F G : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (hzb : z ≤ b)
    (he : E ≤ Real.exp (-(1 / 2 : ℝ) * b)) (hf : Real.exp (-(29 / 50 : ℝ) * a) ≤ F)
    (hp : 0 ≤ Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)
    (hm :
      0 ≤
        Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
          F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)
    (hG :
      G ≤
        ((27 / 25 : ℝ) ^ 5 / 120 * E) *
          (Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
            F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 a)) :
    G ≤ quarterGammaFirstCorrection z := by
  have h := quarter_first_correction_interval ha haz hzb
  have hm' :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hf hp) (Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0)
  have he' := mul_le_mul_of_nonneg_left he (by norm_num only : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
  exact hG.trans ((mul_le_mul he' hm' hm (quarter_gamma_factor_nonneg _)).trans h)

end PseudoPrime.PrimeTestBounds.MillerRabin
