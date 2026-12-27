/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterConductor644
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterTriple644

/-! # Radius monotonicity of the additional reflected recovery in section 122 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The radius-dependent factor of one reflected prime-power contribution.
The shift includes the logarithm of the prime power through the parameter v. -/
noncomputable def quarterRecoveryFactor (v r : ℝ) : ℝ :=
  r ^ (-(107 / 50) : ℝ) * (v + 2 * Real.log r) ^ 5

private theorem recovery_factor_deriv (v : ℝ) {r : ℝ} (hr : 0 < r) :
    let z := v + 2 * Real.log r
    HasDerivAt (quarterRecoveryFactor v) (r ^ (-(107 / 50) : ℝ) * z ^ 4 * (10 - (107 / 50) * z) / r)
      r := by
  exact quarter_radial_deriv_644 (107 / 50) v hr

private theorem recovery_log_lower {r : ℝ} (hr : 316 ≤ r) : 4 ≤ Real.log r := by
  have hp : 0 < r := by linarith only [hr]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
  apply (Real.le_log_iff_exp_le hp).mpr
  rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num only, Real.exp_natCast_mul]
  linarith only [he, hr]

/-- At radius at least 316, a nonnegative shift makes the reflected factor
decrease: the negative power dominates the logarithmic fifth power. -/
theorem quarter_recovery_factor_antitone {v : ℝ} (hv : 0 ≤ v) :
    AntitoneOn (quarterRecoveryFactor v) (Set.Icc 316 322) := by
  have hd (r : ℝ) (hr : r ∈ Set.Icc 316 322) :=
    recovery_factor_deriv v (show 0 < r by linarith only [hr.1])
  apply
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  have hi : r ∈ Set.Icc (316 : ℝ) 322 := interior_subset hr
  have hl := recovery_log_lower hi.1
  have hp : 0 ≤ r := by linarith only [hi.1]
  rw [(hd r hi).deriv]
  exact
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg hp _) (pow_nonneg (by linarith only [hv, hl]) 4))
        (by linarith only [hv, hl]))
      hp

/-- The additional section 122 reflected recovery uses the fixed Mangoldt
sum on (2701,99000]. Its terms include the radius factor and Mellin constant. -/
noncomputable def quarterRecovery644 (r : ℝ) : ℝ :=
  (4 * (107 / 100 : ℝ) ^ 5 * Real.exp (-(107 / 100) * (2687 / 1000)) / 120) *
    ∑ m ∈ Finset.Ioc 2701 99000,
      (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-(157 / 100) : ℝ)) *
        quarterRecoveryFactor (2687 / 1000 + Real.log m) r

/-- The reflected recovery on the entire section 122 radius interval is at
least its value at 322. Nonnegative Mangoldt weights preserve each termwise
comparison, so the same endpoint certificate will serve all four rows. -/
theorem quarter_recovery_at_322 {r : ℝ} (hr : r ∈ Set.Icc 316 322) :
    quarterRecovery644 322 ≤ quarterRecovery644 r := by
  unfold quarterRecovery644
  apply mul_le_mul_of_nonneg_left _ (quarter_conductor_coeff_nonneg)
  apply Finset.sum_le_sum
  intro m hm
  have hm1 : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from (by decide : 1 ≤ 2701).trans (Finset.mem_Ioc.mp hm).1.le)
  have hv : 0 ≤ (2687 / 1000 : ℝ) + Real.log m := by linarith only [Real.log_nonneg hm1]
  exact
    mul_le_mul_of_nonneg_left
      (quarter_recovery_factor_antitone hv hr (Set.right_mem_Icc.mpr (by norm_num only)) hr.2)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _))

end PseudoPrime.PrimeTestBounds.MillerRabin
