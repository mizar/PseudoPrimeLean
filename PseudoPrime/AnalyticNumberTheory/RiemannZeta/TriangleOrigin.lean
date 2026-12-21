/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleMoments
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Origin estimates for the triangular moments -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The quartic majorant integrates to a strictly negative contribution
on the unit interval. The integrand at zero is immaterial. -/
theorem triangle_first_origin :
    (∫ t in Set.Ioc (0 : ℝ) 1, triangleIntegrand (fun u ↦ 1 / u) t) ≤ -1 / 72 + 1 / 5760 := by
  let f := fun t : ℝ ↦ -t / 36 + t ^ 3 / 1440
  have hc : Continuous f :=
    (continuous_id'.neg.div_const 36).add ((continuous_id'.pow 3).div_const 1440)
  have hd (t : ℝ) : HasDerivAt (fun u ↦ -(u ^ 2) / 72 + u ^ 4 / 5760) (f t) t := by
    convert
      (((hasDerivAt_pow 2 t).neg.div_const 72).add ((hasDerivAt_pow 4 t).div_const 5760)) using 1
    norm_num only [Nat.cast_ofNat, f]
    ring
  have he : (∫ t in Set.Ioc (0 : ℝ) 1, f t) = -1 / 72 + 1 / 5760 := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
    norm_num only
  rw [← he]
  apply
    MeasureTheory.setIntegral_mono_on (triangle_log_integrable.mono_set Set.Ioc_subset_Ioi_self)
      (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
  intro t ht
  rw [triangleIntegrand, ite_eq_right (not_lt.mpr ht.2), ← mul_div_assoc, mul_one, div_le_iff₀ ht.1]
  dsimp only [f]
  linarith only [Analysis.triangleModulus_quartic ht.1]

/-- The integral of -t log t divided by 36 is 1/144 on (0,1].
The primitive extends continuously to zero by continuity of t log t. -/
private theorem origin_log_integral :
    (∫ t in Set.Ioc (0 : ℝ) 1, -(t * Real.log t) / 36) = 1 / 144 := by
  let F := fun t : ℝ ↦ t ^ 2 / 144 - t * (t * Real.log t) / 72
  have hc : Continuous F :=
    ((continuous_id'.pow 2).div_const 144).sub
      ((continuous_id'.mul Real.continuous_mul_log).div_const 72)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (-(t * Real.log t) / 36) t := by
    have hh := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne')
    convert
      ((hasDerivAt_pow 2 t).div_const 144).sub (((hasDerivAt_id' t).mul hh).div_const 72) using 1
    norm_num only [Nat.cast_ofNat, Pi.mul_apply, mul_inv_cancel₀ ht.1.ne']
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd
      ((Real.continuous_mul_log.neg.div_const 36).intervalIntegrable _ _)]
  norm_num only [F, Real.log_one, Real.log_zero]

/-- The lower bound on K controls the log-weighted integral near zero,
since log t is nonpositive in this interval. -/
theorem triangle_second_origin :
    (∫ t in Set.Ioc (0 : ℝ) 1, triangleIntegrand (fun u ↦ Real.log u / u) t) ≤ 1 / 144 := by
  rw [← origin_log_integral]
  apply
    MeasureTheory.setIntegral_mono_on (triangle_log_sq_integrable.mono_set Set.Ioc_subset_Ioi_self)
      ((Real.continuous_mul_log.neg.div_const 36).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc
  intro t ht
  rw [triangleIntegrand, ite_eq_right (not_lt.mpr ht.2), ← mul_div_assoc, div_le_iff₀ ht.1,
    Pi.neg_apply]
  linarith only [mul_le_mul_of_nonpos_right (Analysis.triangleModulus_lower t)
      (Real.log_nonpos ht.1.le ht.2)]

/-- Split the integral at one and twenty. Only the origin piece contains
the subtraction of the total probability. -/
private theorem split_triangle {f : ℝ → ℝ}
    (hi : MeasureTheory.IntegrableOn (triangleIntegrand f) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (0 : ℝ), triangleIntegrand f t) =
      (∫ t in Set.Ioc (0 : ℝ) 1, triangleIntegrand f t) +
        (∫ t in Set.Ioc (1 : ℝ) 20, Analysis.triangleModulus t * f t) +
        (∫ t in Set.Ioi (20 : ℝ), Analysis.triangleModulus t * f t) := by
  have h : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
  have he :
    triangleIntegrand f =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 1)]
      (fun t ↦ Analysis.triangleModulus t * f t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact ite_eq_left (show 1 < t from ht)
  have hb := (hi.mono_set h).congr_fun_ae he
  have split (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg : MeasureTheory.IntegrableOn g (Set.Ioi a)) :
    (∫ t in Set.Ioi a, g t) = (∫ t in Set.Ioc a b, g t) + ∫ t in Set.Ioi b, g t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab]
    exact
      MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun _ hx hy ↦ (not_lt.mpr hx.2) hy)
        measurableSet_Ioi (hg.mono_set Set.Ioc_subset_Ioi_self)
        (hg.mono_set (Set.Ioi_subset_Ioi hab))
  rw [split 0 1 zero_le_one _ hi, MeasureTheory.integral_congr_ae he,
    split 1 20 (by norm_num only) _ hb, add_assoc]

/-- The two midpoint estimates on the compact interval [1,20],
including quadrature errors for the 608 equal subintervals. -/
@[expose]
def TriangleMiddle : Prop :=
  (∫ t in Set.Ioc (1 : ℝ) 20, Analysis.triangleModulus t * (1 / t)) ≤
      52010965589754 / (32 * 10 ^ 12) + 3 / (24 * 32 ^ 2) ∧
    (∫ t in Set.Ioc (1 : ℝ) 20, Analysis.triangleModulus t * (Real.log t / t)) ≤
      51674012214971 / (32 * 10 ^ 12) + 15 / (24 * 32 ^ 2)

/-- The two tail estimates after retaining the negative sine contribution.
The second bound uses 2 ≤ log 20 ≤ 2.996. -/
@[expose]
def TriangleTail : Prop :=
  (∫ t in Set.Ioi (20 : ℝ), Analysis.triangleModulus t * (1 / t)) ≤
      1 / 10 + 4 / (3 * 400 * 19) - 0.00009625 ∧
    (∫ t in Set.Ioi (20 : ℝ), Analysis.triangleModulus t * (Real.log t / t)) ≤
      0.3996 + 4 / (3 * 400 * 19) * (2.996 + 1 / 3) - 0.0001925

/-- Combining the unconditional origin estimates with the middle and
tail bounds proves both raw moment inequalities and integrability. -/
theorem triangle_moments_of_parts (hm : TriangleMiddle) (ht : TriangleTail) :
    TriangleLogMoments := by
  apply triangle_moments_of_integrals
  constructor
  · rw [split_triangle triangle_log_integrable]
    linarith only [triangle_first_origin, hm.1, ht.1]
  · rw [split_triangle triangle_log_sq_integrable]
    linarith only [triangle_second_origin, hm.2, ht.2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
