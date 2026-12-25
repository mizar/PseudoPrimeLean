/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteOrder
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaPeriodicBound
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteOrder

/-! # Uniform order-64 remainder for endpoint checks -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each of the 64 rising factors has norm at most 4N when the height
and the largest shift fit the cutoff. The height may have either sign. -/
private theorem em_factor_le {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (ht : |s.im| + 64 ≤ 4 * (N : ℝ))
    {j : ℕ} (hj : j < 64) : ‖s + j‖ ≤ 4 * (N : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero, hs,
    abs_of_nonneg (add_nonneg (by norm_num only) (Nat.cast_nonneg j))]
  have hu : (j : ℝ) ≤ 63 := by exact_mod_cast Nat.le_of_lt_succ hj
  linarith only [hu, ht]

/-- The product estimate keeps the factorial exact. The power of N
will cancel against the integrated tail before the numerical comparison. -/
private theorem em_weight_64_le {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ}
    (ht : |s.im| + 64 ≤ 4 * (N : ℝ)) :
    ‖emWeight s 64‖ ≤ (4 * (N : ℝ)) ^ 64 / (Nat.factorial 64 : ℝ) := by
  rw [emWeight, norm_div, Complex.norm_natCast, norm_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ _j ∈ Finset.range 64, 4 * (N : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun _ hj ↦ em_factor_le hs ht (Finset.mem_range.mp hj))
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

/-- Cancel the factorial and the 64th power symbolically. Only the
rational constant remains for normalization. -/
private theorem em_scaled_error {x y f : ℝ} (hf : 0 < f)
    (hy : x ^ 64 * y ≤ 4 * f / 6.28 ^ 64 * (40 / (127 / 2))) :
    (4 * x) ^ 64 / f * y ≤ 1 / 10 ^ 11 := by
  rw [mul_pow, div_mul_eq_mul_div, mul_assoc, div_le_iff₀ hf]
  have h := mul_le_mul_of_nonneg_left hy (by norm_num only : (0 : ℝ) ≤ 4 ^ 64)
  refine h.trans ?_
  rw [show
      4 ^ 64 * (4 * f / 6.28 ^ 64 * (40 / (127 / 2))) =
        (4 ^ 64 * (4 / 6.28 ^ 64 * (40 / (127 / 2)))) * f
      by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num only) hf.le

/-- The exact approximation error is at most 10^(-11) on the critical
line for 128 ≤ N ≤ 1600 and |Im s| + 64 ≤ 4N. This supports arbitrary
integer cutoffs without requiring a square or a rational square root. -/
theorem zeta_em64_error {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 128 ≤ N) (hu : N ≤ 1600)
    (ht : |s.im| + 64 ≤ 4 * (N : ℝ)) : ‖riemannZeta s - emFinite s N 64‖ ≤ 1 / 10 ^ 11 := by
  rw [zeta_em_finite hs hn (by decide : 2 ≤ 64), sub_sub_cancel_left, norm_neg, norm_mul]
  refine (mul_le_mul_of_nonneg_right (em_weight_64_le hs ht) (norm_nonneg _)).trans ?_
  exact
    em_scaled_error (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (em_periodic_64_scaled hs (lt_of_lt_of_le (by decide) hn) hu)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
