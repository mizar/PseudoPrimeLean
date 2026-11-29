/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthGap

/-! # Shared endpoint bounds for the width-five interior cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational bounds on the common logarithm in the width-five gap. -/
public theorem interior_log17_bounds :
    (28332 / 10000 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 28333 / 10000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 17) (j := 4) (n := 48) (lo := 28332 / 10000)
      (hi := 28333 / 10000) (by decide +kernel)

/-- Rational bounds on the common square root in the width-five gap. -/
public theorem interior_sqrt17_bounds :
    (41231 / 10000 : ℝ) ≤ Real.sqrt 17 ∧ Real.sqrt 17 ≤ 41232 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num only),
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩⟩

/-- A rational lower bound on the width-five endpoint expression implies
strict positivity of the actual gap at that radius. -/
public theorem interior_width5_endpoint_pos {s J r zl zu tl tu : ℝ} (hJ : 0 < J) (hr : 0 < r)
    (hβ : 2 / s - 8 ≤ 0) (hz : 0 ≤ zl) (hlog : zl ≤ Real.log r ∧ Real.log r ≤ zu) (ht : 0 < tl)
    (hsqrt : tl ≤ Real.sqrt r ∧ Real.sqrt r ≤ tu) (hcoef : 0 ≤ 17 - zl - (28332 / 10000 : ℝ) / 2)
    (h :
      ((64 - 20 / s) + (2 / s - 8) * zu) * r -
          2 * (41232 / 10000) * (17 - zl - (28332 / 10000 : ℝ) / 2) -
          (81 / 100) *
            (30 + 28 * zu - 3 * zl ^ 2 - 16 * (28332 / 10000) + zu * (28333 / 10000) +
              (28333 / 10000 : ℝ) ^ 2 / 4) -
          (594 * (r + r⁻¹) + 1902 * (tu + tl⁻¹) + 4992) / J >
        0) :
    0 < interiorWidthGap 5 (81 / 100) s J 594 1902 r := by
  apply
    interior_width_endpoint_pos (by norm_num only) hJ (by norm_num only) (by norm_num only) hr hβ hz
      hlog.1 hlog.2 (by norm_num only) interior_log17_bounds.1 interior_log17_bounds.2
      interior_sqrt17_bounds.2 ht hsqrt.1 hsqrt.2
  · norm_num only at hcoef ⊢
    exact hcoef
  · norm_num only at h ⊢
    exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
