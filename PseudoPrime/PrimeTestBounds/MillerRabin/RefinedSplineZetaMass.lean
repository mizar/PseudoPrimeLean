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
    · rw [refinedAppendixRemainder, ite_eq_left hu, Set.indicator_of_mem hu, mul_sub,
        mul_left_comm (Real.exp _) refinedAppendixJump, ← Real.exp_add,
        show -u / 2 + -u / 2 = -u by ring, sub_add_cancel]
    · rw [refinedAppendixRemainder, ite_eq_right hu, Set.indicator_of_notMem hu, sub_zero, add_zero]
  rw [refinedAppendixMass, he,
    MeasureTheory.integral_add (weighted_refined_appendix_remainder_integrable hcontrols) hgi,
    hgint, add_sub_cancel_right]

/-- Above the right support, the oriented pole integral gives the full
Appendix A mass minus the jump, with the explicit exponential tail restored. -/
theorem refined_appendix_positive_pole {S : ℝ} (hS : 51 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    (∫ y in Set.Ioi (0 : ℝ), refinedAppendixZetaTest S y * Real.exp (y / 2)) =
      Real.exp (S / 2) * (refinedAppendixMass - refinedAppendixJump) +
        refinedAppendixJump * Real.exp (-S / 2) := by
  have hsplit :=
    MeasureTheory.integral_add_compl (s := Set.Iio S) measurableSet_Iio
      (weighted_refined_appendix_remainder_integrable hcontrols)
  rw [Set.compl_Iio, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici,
    refined_appendix_remainder_mass hcontrols, refined_appendix_remainder_tail hS] at hsplit
  rw [refined_appendix_positive_pole_truncation, eq_sub_of_add_eq hsplit, mul_sub]
  have he : Real.exp (S / 2) * Real.exp (-S) = Real.exp (-S / 2) := by
    rw [← Real.exp_add, show S / 2 + -S = -S / 2 by ring]
  rw [mul_left_comm (Real.exp _) (-refinedAppendixJump), he, neg_mul, sub_neg_eq_add]

/-- The Fourier–Laplace pole term of the Appendix A test separates into
its exact mass contribution, the truncated exponential correction, and
the remaining decaying half-line integral. -/
theorem refined_appendix_zeta_fourier_pole {S : ℝ} (hS : 51 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      ((Real.exp (S / 2) * (refinedAppendixMass - refinedAppendixJump) +
            refinedAppendixJump * Real.exp (-S / 2) +
            ∫ y in Set.Ioi (0 : ℝ), refinedAppendixZetaTest S y * Real.exp (-y / 2) :
          ℝ) :
        ℂ) := by
  rw [even_compact_fourier_pole _ (continuous_refined_appendix_zeta_test S hcontrols)
      (compact_support_refined_appendix_zeta_test S) (refined_appendix_zeta_test_even S),
    refined_appendix_positive_pole hS hcontrols]

/-- The Appendix A mass lower bound and the two explicit-formula
estimates give a rejecting prime for a uniform Korselt triple at the
smaller tail coefficient. The two estimates are required for the actual
envelope and the actual signed sum on its support. -/
theorem refined_appendix_ukt_tail_of_bounds {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) (hL : 10 ^ 25 ≤ Real.log n)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hJ : (∫ u : ℝ, refinedSplineLinear u ^ 2) * 1.2828550359318288975508 ≤ refinedAppendixMass)
    (hupper :
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
        (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
            (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
              (splinePairTrace hp hq hr m *
                refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m))) ≤
          2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3)
    (hlower :
      let X := 0.2700612758898217516112 * Real.log n ^ 2
      (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
          (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
        ∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) := by
  let X := 0.2700612758898217516112 * Real.log (n : ℝ) ^ 2
  let P :=
    ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
      (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
        (splinePairTrace hp hq hr m *
          refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m))
  have hpos := (by norm_num only : (0 : ℝ) < 10 ^ 25).trans_le hL
  have hX : 0 < X := mul_pos (by norm_num only) (sq_pos_of_pos hpos)
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds hcontrols
  apply refined_endpoint_witness_of_jump hRH refined_spline_norm_ge_two hJ hj₀.le hj.le hL (P := P)
  dsimp only
  intro hpass
  refine ⟨hupper hpass, ?_⟩
  have hsigned := refined_appendix_sum_le_signed hn ho hu hprod hp hq hr hX hpass
  rw [refined_appendix_sum_split_zeta hX] at hsigned
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hX).ne').mpr
    exact (Real.mul_self_sqrt hX.le).symm
  change
    refinedAppendixMass * Real.sqrt X +
          refinedAppendixJump * ((Chebyshev.psi X - X) / Real.sqrt X) -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      P
  rw [sub_div, mul_sub, hroot]
  have hlow :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) :=
    hlower
  change _ ≤ P at hsigned
  rw [mul_div_assoc] at hsigned
  linarith only [hlow, hsigned]

end PseudoPrime.PrimeTestBounds.MillerRabin
