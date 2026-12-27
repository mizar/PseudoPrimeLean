/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaTest
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import Mathlib.Tactic.Ring

/-! # Laplace mass of the Appendix A zeta test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The weighted remainder is integrable. It is continuous on a
compact middle interval and equals zero or an integrable exponential
on the two exterior half-lines. -/
theorem weighted_refined_appendix_remainder_integrable
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u / 2) * refinedAppendixRemainder u) := by
  let f (u : ℝ) := Real.exp (-u / 2) * refinedAppendixRemainder u
  let a : ℝ := 155 / 10 ^ 8 - 13 / 2
  have hExp : Continuous (fun u : ℝ ↦ Real.exp (-u / 2)) :=
    Real.continuous_exp.comp ((continuous_id : Continuous (fun u : ℝ ↦ u)).neg.div_const 2)
  have hmid : MeasureTheory.IntegrableOn f (Set.Icc a 51) :=
    (hExp.mul (continuous_refined_appendix_remainder hcontrols)).integrableOn_Icc
  have hl : MeasureTheory.IntegrableOn f (Set.Iio a) := by
    have hz : MeasureTheory.IntegrableOn (0 : ℝ → ℝ) (Set.Iio a) :=
      (MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume).integrableOn
    apply hz.congr_fun _ measurableSet_Iio
    intro u hu
    simp only [f, refined_appendix_remainder_zero_left hu, mul_zero, Pi.zero_apply]
  have hr : MeasureTheory.IntegrableOn f (Set.Ioi (51 : ℝ)) := by
    have he :
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ -refinedAppendixJump * Real.exp (-u)) (Set.Ioi 51) :=
      (integrableOn_exp_neg_Ioi 51).const_mul (-refinedAppendixJump)
    apply he.congr_fun _ measurableSet_Ioi
    intro u hu
    have hu' : (51 : ℝ) ≤ u := hu.le
    dsimp only [f]
    rw [refined_appendix_remainder_exp_right hu', mul_left_comm, ← Real.exp_add,
      show -u / 2 + -u / 2 = -u by ring]
  have hleft : MeasureTheory.IntegrableOn f (Set.Iic (51 : ℝ)) := by
    rw [← Set.Iio_union_Icc_eq_Iic (show a ≤ 51 by norm_num only [a])]
    exact hl.union hmid
  rw [← MeasureTheory.integrableOn_univ, ←
    (Set.Iic_union_Ioi : Set.Iic (51 : ℝ) ∪ Set.Ioi 51 = Set.univ)]
  exact hleft.union hr

/-- The positively oriented pole integral is the weighted remainder
integrated up to the cutoff, multiplied by the cutoff square root. -/
theorem refined_appendix_positive_pole_truncation (S : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), refinedAppendixZetaTest S y * Real.exp (y / 2)) =
      Real.exp (S / 2) * ∫ u in Set.Iio S, Real.exp (-u / 2) * refinedAppendixRemainder u := by
  let f (u : ℝ) := Real.exp (-u / 2) * refinedAppendixRemainder u
  have he :
    (∫ y in Set.Ioi (0 : ℝ), refinedAppendixZetaTest S y * Real.exp (y / 2)) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (S / 2) * f (S - y) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change refinedAppendixZetaTest S y * Real.exp (y / 2) = Real.exp (S / 2) * f (S - y)
    rw [refinedAppendixZetaTest, abs_of_pos hy]
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add, show S / 2 + -(S - y) / 2 = y / 2 by ring, mul_comm]
  rw [he, MeasureTheory.integral_const_mul, spline_reflect_Ioi]

/-- Under the Laplace weight, removing the one-sided exponential
subtracts exactly the jump height from the envelope mass. -/
theorem refined_appendix_remainder_mass
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    (∫ u : ℝ, Real.exp (-u / 2) * refinedAppendixRemainder u) =
      refinedAppendixMass - refinedAppendixJump := by
  let g := (Set.Ici (0 : ℝ)).indicator (fun u ↦ refinedAppendixJump * Real.exp (-u))
  have hgi : MeasureTheory.Integrable g := by
    apply (MeasureTheory.integrable_indicator_iff measurableSet_Ici).2
    rw [MeasureTheory.IntegrableOn, ←
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici]
    exact (integrableOn_exp_neg_Ioi 0).const_mul refinedAppendixJump
  have hgint : (∫ u : ℝ, g u) = refinedAppendixJump := by
    dsimp only [g]
    rw [MeasureTheory.integral_indicator measurableSet_Ici, ←
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici,
      MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have he :
    (fun u : ℝ ↦ Real.exp (-u / 2) * refinedAppendixEnvelope u) = fun u ↦
      Real.exp (-u / 2) * refinedAppendixRemainder u + g u := by
    funext u
    dsimp only [g]
    by_cases hu : 0 ≤ u
    · rw [refinedAppendixRemainder, ite_eq_left hu, Set.indicator_of_mem (s := Set.Ici 0) hu,
        mul_sub, mul_left_comm (Real.exp _) refinedAppendixJump, ← Real.exp_add,
        show -u / 2 + -u / 2 = -u by ring, sub_add_cancel]
    · rw [refinedAppendixRemainder, ite_eq_right hu, Set.indicator_of_notMem (s := Set.Ici 0) hu,
        sub_zero, add_zero]
  rw [refinedAppendixMass, he,
    MeasureTheory.integral_add (weighted_refined_appendix_remainder_integrable hcontrols) hgi,
    hgint, add_sub_cancel_right]

end PseudoPrime.PrimeTestBounds.MillerRabin
