/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Shape of the refined middle-interval scalar bound for `S ≥ 50` -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The coefficient of the logarithmic quadratic term in the middle-interval bound. -/
noncomputable def refinedMidScalarA : ℝ :=
  1.371 / (8 * Real.pi)

/-- The scalar factor in the middle-interval bound once `S ≥ 50`, where the correction
for `S < 50` vanishes. -/
noncomputable def refinedMidTailFactor (S : ℝ) : ℝ :=
  -153.42 + 156 * Real.exp (-S / 2) + refinedMidScalarA * (S * (S - Real.log S))

/-- The scalar upper-bound function on `S ≥ 50`, obtained by damping the factor by `exp (-S/2)`. -/
noncomputable def refinedMidTailValue (S : ℝ) : ℝ :=
  Real.exp (-S / 2) * refinedMidTailFactor S

/-- The derivative of the scalar upper-bound function after removing the positive exponential.
Its sign controls the monotonicity of `refinedMidTailValue`. -/
noncomputable def refinedMidTailSlope (S : ℝ) : ℝ :=
  -78 * Real.exp (-S / 2) + refinedMidScalarA * (2 * S - Real.log S - 1) -
    refinedMidTailFactor S / 2

private theorem mid_hasDerivAt_exp (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-(1 / 2) * Real.exp (-s / 2)) s := by
  convert ((hasDerivAt_id s).neg.div_const 2).exp using 1
  · funext x
    simp only [Pi.neg_apply, id_eq]
  · simp only [Pi.neg_apply, id_eq]
    ring

private theorem mid_hasDerivAt_factor {s : ℝ} (hs : 0 < s) :
    HasDerivAt refinedMidTailFactor
      (-78 * Real.exp (-s / 2) + refinedMidScalarA * (2 * s - Real.log s - 1)) s := by
  unfold refinedMidTailFactor
  have h := ((mid_hasDerivAt_exp s).const_mul 156).const_add (-153.42)
  have hlog := Real.hasDerivAt_log hs.ne'
  have hpoly := ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub hlog)).const_mul refinedMidScalarA
  convert h.add hpoly using 1
  · funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  · simp only [Pi.sub_apply, id_eq]
    rw [mul_sub s, mul_one s, mul_inv_cancel₀ hs.ne']
    ring

/-- At positive `s`, the derivative of the scalar upper-bound function is the slope factor
multiplied by the positive exponential. -/
theorem refined_mid_tail_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt refinedMidTailValue (Real.exp (-s / 2) * refinedMidTailSlope s) s := by
  unfold refinedMidTailValue refinedMidTailSlope
  convert (mid_hasDerivAt_exp s).mul (mid_hasDerivAt_factor hs) using 1
  ring

private theorem mid_hasDerivAt_slope {s : ℝ} (hs : 0 < s) :
    HasDerivAt refinedMidTailSlope
      (78 * Real.exp (-s / 2) + refinedMidScalarA * (5 / 2 - s⁻¹ - s + Real.log s / 2)) s := by
  unfold refinedMidTailSlope
  have hlog := Real.hasDerivAt_log hs.ne'
  have h := (((hasDerivAt_id s).const_mul 2).sub hlog).sub_const 1
  convert
    (((mid_hasDerivAt_exp s).const_mul (-78)).add (h.const_mul refinedMidScalarA)).sub
      ((mid_hasDerivAt_factor hs).div_const 2) using
    1
  · funext x
    simp only [Pi.sub_apply, Pi.add_apply, id_eq]
  · ring

private theorem mid_a_ge : (1 / 25 : ℝ) ≤ refinedMidScalarA := by
  unfold refinedMidScalarA
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).2
  linarith only [Real.pi_lt_four]

private theorem mid_exp_le {s : ℝ} (hs : 50 ≤ s) : Real.exp (-s / 2) ≤ 1 / 100 := by
  have heq : Real.exp (25 / 2 : ℝ) ^ 2 = Real.exp 25 := by
    calc
      _ = Real.exp ((2 : ℕ) * (25 / 2 : ℝ)) := (Real.exp_natCast_mul 2 _).symm
      _ = _ := congrArg Real.exp (by norm_num only)
  have h25 : (100 : ℝ) ≤ Real.exp 25 := by
    rw [← heq]
    have hhalf : (1 + 25 / 2 : ℝ) ≤ Real.exp (25 / 2) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hzero : (0 : ℝ) ≤ 1 + 25 / 2 := by norm_num only
    exact (by norm_num only : (100 : ℝ) ≤ (1 + 25 / 2) ^ 2).trans (pow_le_pow_left₀ hzero hhalf 2)
  calc
    _ ≤ Real.exp (-25) := Real.exp_le_exp.mpr (by linarith only [hs])
    _ = 1 / Real.exp 25 := by rw [Real.exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num only) h25

private theorem mid_slope_deriv_neg {s : ℝ} (hs : 50 ≤ s) :
    78 * Real.exp (-s / 2) + refinedMidScalarA * (5 / 2 - s⁻¹ - s + Real.log s / 2) < 0 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 50) hs
  have hlog := Real.log_le_sub_one_of_pos hs0
  have hi := inv_nonneg.mpr hs0.le
  have hb : (5 / 2 : ℝ) - s⁻¹ - s + Real.log s / 2 ≤ -22 := by linarith only [hi, hs, hlog]
  have hA : 0 ≤ refinedMidScalarA := (by norm_num only : (0 : ℝ) ≤ 1 / 25).trans mid_a_ge
  have hprod :=
    (mul_le_mul_of_nonneg_left hb hA).trans
      (mul_le_mul_of_nonpos_right mid_a_ge (by norm_num only : (-22 : ℝ) ≤ 0))
  linarith only [mid_exp_le hs, hprod]

/-- The slope factor is strictly decreasing on `S ≥ 50`, by the negative derivative estimate. -/
theorem refined_mid_slope_strictAnti : StrictAntiOn refinedMidTailSlope (Set.Ici 50) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 50)
  · intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 50) hs
    exact (mid_hasDerivAt_slope hs0).continuousAt.continuousWithinAt
  · intro s hs
    simp only [interior_Ici, Set.mem_Ioi] at hs
    rw [(mid_hasDerivAt_slope (lt_trans (by norm_num only : (0 : ℝ) < 50) hs)).deriv]
    exact mid_slope_deriv_neg hs.le

/-- If the slope at `t ≥ 50` is nonnegative, the scalar bound is nondecreasing between
`50` and `t` by the derivative sign on that interval. -/
theorem refined_mid_tail_mono {t : ℝ} (ht : 50 ≤ t) (hD : 0 ≤ refinedMidTailSlope t) :
    MonotoneOn refinedMidTailValue (Set.Icc 50 t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro s hs
    have h0 : (0 : ℝ) < s := (by norm_num only : (0 : ℝ) < 50).trans_le hs.1
    exact (refined_mid_tail_hasDerivAt h0).continuousAt.continuousWithinAt
  · intro s hs
    have hm : s ∈ Set.Icc (50 : ℝ) t := interior_subset hs
    have h0 : (0 : ℝ) < s := (by norm_num only : (0 : ℝ) < 50).trans_le hm.1
    exact (refined_mid_tail_hasDerivAt h0).differentiableAt.differentiableWithinAt
  · intro s hs
    have hm : s ∈ Set.Icc (50 : ℝ) t := interior_subset hs
    have h0 : (0 : ℝ) < s := (by norm_num only : (0 : ℝ) < 50).trans_le hm.1
    rw [(refined_mid_tail_hasDerivAt h0).deriv]
    exact
      mul_nonneg (Real.exp_pos _).le
        (hD.trans (refined_mid_slope_strictAnti.antitoneOn hm.1 ht hm.2))

/-- If the slope at `t ≥ 50` is nonpositive, the scalar bound is nonincreasing from `t` onward
by the derivative sign on that half-line. -/
theorem refined_mid_tail_anti {t : ℝ} (ht : 50 ≤ t) (hD : refinedMidTailSlope t ≤ 0) :
    AntitoneOn refinedMidTailValue (Set.Ici t) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro s hs
    have h0 : (0 : ℝ) < s := (by norm_num only : (0 : ℝ) < 50).trans_le (ht.trans hs)
    exact (refined_mid_tail_hasDerivAt h0).continuousAt.continuousWithinAt
  · intro s hs
    have hm : s ∈ Set.Ici t := interior_subset hs
    have h0 : (0 : ℝ) < s := (by norm_num only : (0 : ℝ) < 50).trans_le (ht.trans hm)
    exact (refined_mid_tail_hasDerivAt h0).differentiableAt.differentiableWithinAt
  · intro s hs
    have hm : s ∈ Set.Ici t := interior_subset hs
    have h50 : 50 ≤ s := ht.trans hm
    rw [(refined_mid_tail_hasDerivAt ((by norm_num only : (0 : ℝ) < 50).trans_le h50)).deriv]
    exact
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        ((refined_mid_slope_strictAnti.antitoneOn ht h50 hm).trans hD)

/-- A uniform strict bound on a band containing the slope sign change holds on all of `S ≥ 50`.
Outside the band, compare to an endpoint using the corresponding monotonicity. -/
theorem refined_mid_tail_lt_of_peak_band {left right cap s : ℝ} (hleft : 50 ≤ left)
    (hband : left ≤ right) (hs : 50 ≤ s) (hl : 0 ≤ refinedMidTailSlope left)
    (hr : refinedMidTailSlope right ≤ 0)
    (hcap : ∀ x ∈ Set.Icc left right, refinedMidTailValue x < cap) :
    refinedMidTailValue s < cap := by
  rcases le_or_gt s left with hsl | hsl
  · exact
      ((refined_mid_tail_mono hleft hl) ⟨hs, hsl⟩ ⟨hleft, le_rfl⟩ hsl).trans_lt
        (hcap left ⟨le_rfl, hband⟩)
  rcases le_or_gt s right with hsr | hsr
  · exact hcap s ⟨hsl.le, hsr⟩
  have hanti := refined_mid_tail_anti (hleft.trans hband) hr
  exact
    (hanti (Set.mem_Ici.mpr (le_refl right)) (Set.mem_Ici.mpr hsr.le) hsr.le).trans_lt
      (hcap right ⟨hband, le_rfl⟩)

end PseudoPrime.PrimeTestBounds.MillerRabin
