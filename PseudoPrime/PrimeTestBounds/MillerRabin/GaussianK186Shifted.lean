/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighProfileBound
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GammaWindow

/-! # Shifted finite comparison for the K186 kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At height 35 or above, a shift of at most 2.97 costs at most `557 / 500`
in the principal and conductor terms of the finite comparison. -/
theorem k186_shift_margin {z s : ℝ} (hz : 35 ≤ z) (hs : s ∈ Set.Icc 0 (297 / 100)) :
    s * (3 / 8 + 2 * (Real.exp (-(11 / 4 : ℝ) * z) * HighGaussianKernel.k186.realProfile.eval z)) ≤
      557 / 500 := by
  have hf := k186_profile_ray_le hz
  have hcost :=
    mul_le_mul_of_nonneg_left
      (show
        3 / 8 + 2 * (Real.exp (-(11 / 4 : ℝ) * z) * HighGaussianKernel.k186.realProfile.eval z) ≤
          3 / 8 + 2 / 100000
        by linarith only [hf])
      hs.1
  have hcap := mul_le_mul_of_nonneg_right hs.2 (by norm_num only : (0 : ℝ) ≤ 3 / 8 + 2 / 100000)
  linarith only [hcost, hcap]

end PseudoPrime.PrimeTestBounds.MillerRabin
