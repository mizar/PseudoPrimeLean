/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences

/-! # Smoothed differences retaining a deterministic logarithmic correction -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- For positive ordered cutoffs and nonnegative c, absolute bounds on the corrected
smoothed errors S(t)-t+c log t give logarithm-free upper and lower bounds on psi+c.
Add c log(y/x) to the exact positive-coefficient finite differences before applying the
logarithmic tangents. This keeps deterministic logarithmic drift out of the error budget. -/
theorem psi_bounds_of_log_shift_error_without_log {x y Ex Ey c : ℝ} (hc : 0 ≤ c) (hx : 0 < x)
    (hxy : x < y) (hxE : |logWeightedMangoldtSum x - x + c * Real.log x| ≤ Ex)
    (hyE : |logWeightedMangoldtSum y - y + c * Real.log y| ≤ Ey) :
    Chebyshev.psi x + c ≤ y + (Ex + Ey) * y / (y - x) ∧
      x - (Ex + Ey) * x / (y - x) ≤ Chebyshev.psi y + c := by
  have hy : 0 < y := hx.trans hxy
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hlo : (y - x) / y ≤ Real.log (y / x) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [inv_div, one_sub_div hy.ne'] at h
    exact h
  have hhi : Real.log (y / x) ≤ (y - x) / x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [div_sub_one hx.ne'] at h
    exact h
  have h := logWeightedMangoldtSum_difference_bounds hx hxy.le
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hEx := abs_le.mp hxE
  have hEy := abs_le.mp hyE
  have hu := mul_le_mul_of_nonneg_left hlo (add_nonneg (Chebyshev.psi_nonneg x) hc)
  have hl := mul_le_mul_of_nonneg_left hhi (add_nonneg (Chebyshev.psi_nonneg y) hc)
  rw [Real.log_div hy.ne' hx.ne'] at hu hl
  have hupper : (Chebyshev.psi x + c) * (y - x) / y ≤ y - x + Ex + Ey := by
    rw [mul_div_assoc]
    linarith only [hu, h.1, hEx.1, hEy.2]
  have hlower : y - x - Ex - Ey ≤ (Chebyshev.psi y + c) * (y - x) / x := by
    rw [mul_div_assoc]
    linarith only [hl, h.2, hEx.2, hEy.1]
  have hu' := (div_le_iff₀ hy).mp hupper
  have hl' := (le_div_iff₀ hx).mp hlower
  constructor
  · apply (mul_le_mul_iff_left₀ hd).mp
    calc
      (Chebyshev.psi x + c) * (y - x) ≤ (y - x + Ex + Ey) * y := hu'
      _ = (y + (Ex + Ey) * y / (y - x)) * (y - x) := by
        simp only [add_mul, div_mul_cancel₀ _ hd.ne']
        ring
  · apply (mul_le_mul_iff_left₀ hd).mp
    calc
      (x - (Ex + Ey) * x / (y - x)) * (y - x) = (y - x - Ex - Ey) * x := by
        simp only [sub_mul, div_mul_cancel₀ _ hd.ne']
        ring
      _ ≤ (Chebyshev.psi y + c) * (y - x) := hl'

end PseudoPrime.AnalyticNumberTheory.Arithmetic
