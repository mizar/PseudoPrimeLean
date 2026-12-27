/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
public import PseudoPrime.AnalyticNumberTheory.Gamma.GammaFactorRefinedBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residual gamma estimate for the Appendix A zeta test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A uniform integer height bound controls each convolution coefficient.
The coefficient contains at most 289279 products of two interior samples. -/
theorem refined_conv_coeff_abs_le (k : ℕ) {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ i, |refinedSplineSample i| ≤ B) : |refinedSplineConvCoeff k| ≤ 289279 * (B * B) := by
  unfold refinedSplineConvCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Icc (k - 289278) (min k 289278), (B * B) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (h _) (h _) (abs_nonneg _) hB
    _ ≤ 289279 * (B * B) := by
      have hsub : Finset.Icc (k - 289278) (min k 289278) ⊆ Finset.Icc 0 289278 :=
        Finset.Icc_subset_Icc (Nat.zero_le _) (min_le_right _ _)
      have hcard : (Finset.Icc (k - 289278) (min k 289278)).card ≤ 289279 :=
        (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc])
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard' : ((Finset.Icc (k - 289278) (min k 289278)).card : ℤ) ≤ 289279 := by
        exact Int.ofNat_le.mpr hcard
      exact mul_le_mul_of_nonneg_right hcard' (mul_nonneg hB hB)

/-- A uniform exponential bound on the linear spline bounds its translated
self-convolution by the squared bound times the width of the spline support. -/
theorem refined_weighted_kernel_le {A e u : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ A) :
    |refinedSplineTranslatedKernel e u * Real.exp ((u - e) / 2)| ≤ (113 / 4) * A ^ 2 := by
  let I : Set ℝ := Set.Icc (-(13 / 4)) 25
  let f (v : ℝ) :=
    Real.exp ((u - e) / 2) * (refinedSplineLinear v * refinedSplineLinear (u - e - v))
  have hzero (v : ℝ) (hv : v ∉ I) : f v = 0 := by
    have hout : v ≤ -13 / 4 ∨ 25 ≤ v := by
      rw [neg_div]
      rcases not_and_or.mp hv with hleft | hright
      · exact Or.inl (le_of_lt (lt_of_not_ge hleft))
      · exact Or.inr (le_of_lt (lt_of_not_ge hright))
    simp only [f, refined_spline_linear_zero hout, zero_mul, mul_zero]
  have hm : MeasureTheory.volume I < ⊤ := isCompact_Icc.measure_lt_top
  have hb (v : ℝ) (_ : v ∈ I) : ‖f v‖ ≤ A ^ 2 := by
    rw [Real.norm_eq_abs]
    change
      |Real.exp ((u - e) / 2) * (refinedSplineLinear v * refinedSplineLinear (u - e - v))| ≤ A ^ 2
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      show (u - e) / 2 = v / 2 + (u - e - v) / 2 from by ring, Real.exp_add]
    calc
      _ =
          (|refinedSplineLinear v| * Real.exp (v / 2)) *
            (|refinedSplineLinear (u - e - v)| * Real.exp ((u - e - v) / 2)) :=
        by ring
      _ ≤ A * A :=
        mul_le_mul (h v) (h (u - e - v)) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hA
      _ = _ := (pow_two A).symm
  have H := MeasureTheory.norm_setIntegral_le_of_norm_le_const hm hb
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Real.norm_eq_abs] at H
  change
    |(∫ v : ℝ,
          Real.exp ((u - e) / 2) * (refinedSplineLinear v * refinedSplineLinear (u - e - v)))| ≤
      _ at H
  rw [MeasureTheory.integral_const_mul, ← refinedSplineTranslatedKernel, mul_comm] at H
  simpa only [I, Real.volume_real_Icc, sub_neg_eq_add, mul_comm,
    max_eq_left (by norm_num only : (0 : ℝ) ≤ 113 / 4),
    show (25 : ℝ) + 13 / 4 = 113 / 4 from by norm_num only] using H

/-- On the nonnegative half-line, the weighted spline bound 2.2 and a jump
between zero and two suffice for the remainder majorant used in the gamma integral. -/
theorem refined_remainder_nonneg_bound {u : ℝ} (hu : 0 ≤ u) (hj₀ : 0 ≤ refinedAppendixJump)
    (hj : refinedAppendixJump ≤ 2) (h : ∀ v : ℝ, |refinedSplineLinear v| * Real.exp (v / 2) ≤ 2.2) :
    |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have hf := refined_weighted_kernel_le (e := e) (u := u) (by norm_num only : (0 : ℝ) ≤ 2.2) h
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hf
  have ht : Real.exp (e / 2) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hf' : |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ 148 := by
    rw [show u / 2 = (u - e) / 2 + e / 2 from by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul hf ht (Real.exp_pos _).le (by norm_num only)).trans (by norm_num only)
  have hj' :
    |refinedAppendixJump * Real.exp (-u / 2)| * Real.exp (u / 2) = refinedAppendixJump := by
    rw [abs_mul, abs_of_nonneg hj₀, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add,
      show -u / 2 + u / 2 = 0 from by ring, Real.exp_zero, mul_one]
  rw [refinedAppendixRemainder, ite_eq_left hu, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq hu]
  have hb :=
    mul_le_mul_of_nonneg_right
      (abs_sub_le (refinedSplineTranslatedKernel e u) 0 (refinedAppendixJump * Real.exp (-u / 2)))
      (Real.exp_pos (u / 2)).le
  rw [sub_zero, zero_sub, abs_neg, add_mul, hj'] at hb
  have hc := (hb.trans (add_le_add hf' hj)).trans (by norm_num only : (148 : ℝ) + 2 ≤ 150)
  have hd := (le_div_iff₀ (Real.exp_pos (u / 2))).mpr hc
  simpa only [e, div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_mul] using hd

/-- The rapidly decaying kernel remaining after removing the leading
exponential part of the zeta gamma integral. -/
noncomputable def splineGammaRemainderKernel (y : ℝ) : ℝ :=
  Real.exp (-(5 / 2) * y) / (1 - Real.exp (-2 * y))

/-- Multiplication by the weighted difference factor removes the
singularity at zero and leaves an integrable exponential majorant. -/
theorem spline_gamma_kernel_mul_le {y : ℝ} (hy : 0 < y) :
    0 ≤ splineGammaRemainderKernel y ∧
      splineGammaRemainderKernel y * (Real.exp (y / 2) - 1) ≤ Real.exp (-2 * y) := by
  have hd : 0 < 1 - Real.exp (-2 * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]))
  refine ⟨div_nonneg (Real.exp_pos _).le hd.le, ?_⟩
  rw [splineGammaRemainderKernel, div_mul_eq_mul_div, div_le_iff₀ hd, mul_sub, mul_one, ←
    Real.exp_add, mul_sub, mul_one, ← Real.exp_add, show -(5 / 2 : ℝ) * y + y / 2 = -2 * y by ring,
    show -2 * y + -2 * y = -4 * y by ring]
  have h := Real.exp_le_exp.mpr (show -4 * y ≤ -(5 / 2 : ℝ) * y by linarith only [hy])
  exact sub_le_sub_left h _

/-- At the real zeta archimedean parameter, shifting the digamma argument by one
bounds the constant left after subtracting the leading exponential kernel. -/
theorem refined_zeta_digamma_constant_le :
    |2 + ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) / 2| ≤ 1 := by
  have h :=
    PseudoPrime.AnalyticNumberTheory.Gamma.abs_digamma_sub_log_pi_half_le_9_10 (r := 5 / 4)
      (by norm_num only) (by norm_num only)
  have hn (m : ℕ) : ((1 / 4 : ℝ) : ℂ) ≠ -(m : ℂ) := by
    intro hm
    have hr := congrArg Complex.re hm
    norm_num only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith only [hr, Nat.cast_nonneg (α := ℝ) m]
  have hrec := congrArg Complex.re (Complex.digamma_apply_add_one _ hn)
  have he : (((5 / 4 : ℝ) : ℂ)) = ((1 / 4 : ℝ) : ℂ) + 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    norm_num only
  rw [he, hrec, Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re] at h
  convert h.trans (by norm_num only : (9 / 10 : ℝ) ≤ 1) using 2
  ring

/-- The archimedean term in the real-space form for the even zeta
test. The argument `c` supplies the constant digamma contribution. -/
noncomputable def refinedAppendixZetaGamma (c S : ℝ) : ℝ :=
  c / 2 * refinedAppendixRemainder S +
    ∫ y in Set.Ioi (0 : ℝ),
      (Real.exp (-y / 2) / (1 - Real.exp (-2 * y))) *
        (refinedAppendixRemainder S - refinedAppendixRemainder (S - y))

/-- Remove the leading exponential term from the gamma kernel. -/
private theorem spline_gamma_kernel_split {y : ℝ} (hy : 0 < y) :
    Real.exp (-y / 2) / (1 - Real.exp (-2 * y)) =
      Real.exp (-y / 2) + splineGammaRemainderKernel y := by
  have hd : 1 - Real.exp (-2 * y) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]))).ne'
  rw [splineGammaRemainderKernel, div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd, mul_sub, mul_one, ←
    Real.exp_add, show -y / 2 + -2 * y = -(5 / 2) * y by ring, sub_add_cancel]

end PseudoPrime.PrimeTestBounds.MillerRabin
