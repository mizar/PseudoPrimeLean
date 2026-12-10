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

/-- The weighted difference hypothesis gives the exponential majorant
pointwise on the positive half-line. -/
private theorem spline_gamma_dom {G : ℝ → ℝ} {K S y : ℝ} (hK : 0 ≤ K) (hy : 0 < y)
    (hdiff : |G S - G (S - y)| ≤ 2 * K * Real.exp (-S / 2) * (Real.exp (y / 2) - 1)) :
    ‖splineGammaRemainderKernel y * (G S - G (S - y))‖ ≤
      (2 * K * Real.exp (-S / 2)) * Real.exp (-2 * y) := by
  obtain ⟨hk, hky⟩ := spline_gamma_kernel_mul_le hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ splineGammaRemainderKernel y * (2 * K * Real.exp (-S / 2) * (Real.exp (y / 2) - 1)) :=
      mul_le_mul_of_nonneg_left hdiff hk
    _ = (2 * K * Real.exp (-S / 2)) * (splineGammaRemainderKernel y * (Real.exp (y / 2) - 1)) := by
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hky
        (mul_nonneg (mul_nonneg (by norm_num only) hK) (Real.exp_pos _).le)

/-- A weighted difference bound controls the residual gamma integral
by the corresponding slope bound times the exponential at the cutoff. -/
theorem abs_spline_gamma_integral_le {G : ℝ → ℝ} {K S : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ y > 0, |G S - G (S - y)| ≤ 2 * K * Real.exp (-S / 2) * (Real.exp (y / 2) - 1)) :
    |∫ y in Set.Ioi (0 : ℝ), splineGammaRemainderKernel y * (G S - G (S - y))| ≤
      K * Real.exp (-S / 2) := by
  let f (y : ℝ) := splineGammaRemainderKernel y * (G S - G (S - y))
  let b := 2 * K * Real.exp (-S / 2)
  let g (y : ℝ) := b * Real.exp (-2 * y)
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0) 0).const_mul b
  have hdom : ∀ y ∈ Set.Ioi (0 : ℝ), ‖f y‖ ≤ g y := by
    intro y hy
    exact spline_gamma_dom hK hy (hdiff y hy)
  have hae : ∀ᵐ y ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)), ‖f y‖ ≤ g y :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono hdom
  have h := MeasureTheory.norm_integral_le_of_norm_le hg hae
  change ‖∫ y in Set.Ioi (0 : ℝ), f y‖ ≤ ∫ y in Set.Ioi (0 : ℝ), g y at h
  dsimp only [g] at h
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0) 0,
    mul_zero, Real.exp_zero] at h
  change |∫ y in Set.Ioi (0 : ℝ), f y| ≤ _
  rw [← Real.norm_eq_abs]
  exact
    h.trans_eq
      (by
        dsimp only [b]; ring)

/-- On the far right the Appendix A remainder is exactly an exponential.
For differences of length at most two, this identity controls the
singularity. For longer differences the weighted magnitude bound suffices. -/
theorem refined_appendix_gamma_diff {M S : ℝ} (hS : 53 ≤ S) (hj : 0 ≤ refinedAppendixJump)
    (hM : 0 ≤ M) (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2)) {y : ℝ}
    (hy : 0 < y) :
    |refinedAppendixRemainder S - refinedAppendixRemainder (S - y)| ≤
      2 * (M + refinedAppendixJump) * Real.exp (-S / 2) * (Real.exp (y / 2) - 1) := by
  let j := refinedAppendixJump
  let a := Real.exp (-S / 2)
  let b := Real.exp (y / 2)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 1 ≤ b := Real.one_le_exp (by linarith only [hy])
  have he : Real.exp (-(S - y) / 2) = a * b := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hright : refinedAppendixRemainder S = -j * a :=
    refined_appendix_remainder_exp_right ((by norm_num only : (51 : ℝ) ≤ 53).trans hS)
  rw [hright]
  by_cases hs : y ≤ 2
  · rw [refined_appendix_remainder_exp_right (by linarith only [hS, hs]), he]
    change |-j * a - -j * (a * b)| ≤ 2 * (M + j) * a * (b - 1)
    rw [show -j * a - -j * (a * b) = j * (a * (b - 1)) by ring,
      abs_of_nonneg (mul_nonneg hj (mul_nonneg ha (sub_nonneg.mpr hb)))]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hj, hM]) (mul_nonneg ha (sub_nonneg.mpr hb))
  · have hb₂ : 2 ≤ b := by
      have h := Real.add_one_le_exp (y / 2)
      change 2 ≤ Real.exp (y / 2)
      linarith only [h, lt_of_not_ge hs]
    have hjM : j + M * b ≤ 2 * (M + j) * (b - 1) := by
      have h₁ := mul_le_mul_of_nonneg_left hb₂ hM
      have h₂ := mul_le_mul_of_nonneg_left hb₂ hj
      nlinarith only [h₁, h₂, hj]
    calc
      _ ≤ |-j * a| + |refinedAppendixRemainder (S - y)| := abs_sub _ _
      _ ≤ j * a + M * (a * b) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hj, abs_of_nonneg ha, ← he]
        exact add_le_add_right (hsize (S - y)) _
      _ = (j + M * b) * a := by ring
      _ ≤ (2 * (M + j) * (b - 1)) * a := mul_le_mul_of_nonneg_right hjM ha
      _ = _ := by ring

/-- The pole and gamma residual after combining the shared half-line integral.
The scalar `c` is the digamma constant minus the logarithm of pi. -/
noncomputable def refinedAppendixGammaResidual (c S : ℝ) : ℝ :=
  (2 + c / 2) * refinedAppendixRemainder S + refinedAppendixJump * Real.exp (-S / 2) +
    ∫ y in Set.Ioi (0 : ℝ),
      splineGammaRemainderKernel y * (refinedAppendixRemainder S - refinedAppendixRemainder (S - y))

/-- On the large tail, use the exact exponential remainder for the two
pole terms and the weighted magnitude estimate for the gamma integral.
The resulting coefficient is `M + 3 * jump`. -/
theorem abs_refined_appendix_gamma_residual_le {c M S : ℝ} (hS : 53 ≤ S) (hc : |2 + c / 2| ≤ 1)
    (hj : 0 ≤ refinedAppendixJump) (hM : 0 ≤ M)
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2)) :
    |refinedAppendixGammaResidual c S| ≤ (M + 3 * refinedAppendixJump) * Real.exp (-S / 2) := by
  let j := refinedAppendixJump
  let a := Real.exp (-S / 2)
  let I :=
    ∫ y in Set.Ioi (0 : ℝ),
      splineGammaRemainderKernel y * (refinedAppendixRemainder S - refinedAppendixRemainder (S - y))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hI : |I| ≤ (M + j) * a :=
    abs_spline_gamma_integral_le (add_nonneg hM hj)
      (fun _ hy ↦ refined_appendix_gamma_diff hS hj hM hsize hy)
  change |(2 + c / 2) * refinedAppendixRemainder S + j * a + I| ≤ _
  rw [refined_appendix_remainder_exp_right ((by norm_num only : (51 : ℝ) ≤ 53).trans hS)]
  change |(2 + c / 2) * (-j * a) + j * a + I| ≤ _
  calc
    _ ≤ |(2 + c / 2) * (-j * a)| + |j * a| + |I| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ j * a + j * a + (M + j) * a := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hj ha), abs_mul, abs_neg, abs_of_nonneg hj,
        abs_of_nonneg ha]
      have hfirst := mul_le_mul_of_nonneg_right hc (mul_nonneg hj ha)
      rw [one_mul] at hfirst
      exact add_le_add (add_le_add_left hfirst _) hI
    _ = _ := by
      dsimp only [j, a]; ring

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

/-- A weighted height bound of 150 suffices for the Appendix A error
coefficient 156 on the large tail. The boundary certificate supplies
the jump bound used in the cancellation. -/
theorem refined_appendix_gamma_residual_le {c S : ℝ} (hS : 53 ≤ S) (hc : |2 + c / 2| ≤ 1)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2)) :
    |refinedAppendixGammaResidual c S| ≤ 156 * Real.exp (-S / 2) := by
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds hcontrols
  have hb : 150 + 3 * refinedAppendixJump ≤ (156 : ℝ) := by linarith only [hj]
  exact
    (abs_refined_appendix_gamma_residual_le hS hc hj₀.le (by norm_num only) hsize).trans
      (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)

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

/-- The leading gamma integral cancels the second half-line pole
integral. The remaining term is the residual estimated above. -/
theorem refined_appendix_gamma_pole_eq {c M S : ℝ} (hS : 53 ≤ S) (hM : 0 ≤ M)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2)) :
    (AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re +
        refinedAppendixZetaGamma c S =
      Real.exp (S / 2) * (refinedAppendixMass - refinedAppendixJump) +
        refinedAppendixGammaResidual c S := by
  let G := refinedAppendixRemainder
  let d (y : ℝ) := G S - G (S - y)
  let w (y : ℝ) := Real.exp (-y / 2)
  let q := splineGammaRemainderKernel
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hj := (refined_appendix_jump_bounds hcontrols).1.le
  have hG := continuous_refined_appendix_remainder hcontrols
  have hwarg (y : ℝ) : -(1 / 2 : ℝ) * y = -y / 2 := by ring
  have hw : MeasureTheory.Integrable w μ := by
    simpa only [w, hwarg, μ, MeasureTheory.IntegrableOn] using
      (integrableOn_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0) 0)
  have hwval : (∫ y, w y ∂μ) = 2 := by
    have hx := integral_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0) 0
    simpa only [μ, w, hwarg, mul_zero, neg_zero, zero_div, Real.exp_zero,
      show (-1 : ℝ) / -(1 / 2) = 2 by norm_num only] using hx
  have ht : MeasureTheory.Integrable (fun y ↦ refinedAppendixZetaTest S y * w y) := by
    have hc : Continuous w := by
      unfold w; fun_prop
    exact
      ((continuous_refined_appendix_zeta_test S hcontrols).mul hc).integrable_of_hasCompactSupport
        (compact_support_refined_appendix_zeta_test S).mul_right
  have hrefl : ∀ᵐ y ∂μ, refinedAppendixZetaTest S y * w y = w y * G (S - y) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
      rw [refinedAppendixZetaTest, abs_of_pos hy, mul_comm]
  have hwi : MeasureTheory.Integrable (fun y ↦ w y * G (S - y)) μ :=
    (ht.integrableOn (s := Set.Ioi 0)).congr hrefl
  have hbase : MeasureTheory.Integrable (fun y ↦ w y * d y) μ := by
    apply ((hw.mul_const (G S)).sub hwi).congr
    filter_upwards with y
    rw [Pi.sub_apply]
    dsimp only [d]
    rw [mul_sub]
  have htail : MeasureTheory.Integrable (fun y ↦ q y * d y) μ := by
    have hdom :
      MeasureTheory.Integrable
        (fun y ↦ (2 * (M + refinedAppendixJump) * Real.exp (-S / 2)) * Real.exp (-2 * y)) μ :=
      (integrableOn_exp_mul_Ioi (by norm_num only : (-2 : ℝ) < 0) 0).const_mul _
    have hqm : Measurable q := by
      unfold q splineGammaRemainderKernel; fun_prop
    have hdc : Continuous d := continuous_const.sub (hG.comp (continuous_const.sub continuous_id))
    exact
      hdom.mono' (hqm.mul hdc.measurable).aestronglyMeasurable
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
          spline_gamma_dom (add_nonneg hM hj) hy (refined_appendix_gamma_diff hS hj hM hsize hy))
  have hsplit :
    (∫ y, (w y / (1 - Real.exp (-2 * y))) * d y ∂μ) = (∫ y, w y * d y ∂μ) + ∫ y, q y * d y ∂μ := by
    rw [← MeasureTheory.integral_add hbase htail]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    change (Real.exp (-y / 2) / (1 - Real.exp (-2 * y))) * d y = _
    rw [spline_gamma_kernel_split hy, add_mul]
  have hbaseval : (∫ y, w y * d y ∂μ) = 2 * G S - ∫ y, refinedAppendixZetaTest S y * w y ∂μ := by
    simp only [d, mul_sub]
    rw [MeasureTheory.integral_sub (hw.mul_const _) hwi, MeasureTheory.integral_mul_const, hwval, ←
      MeasureTheory.integral_congr_ae hrefl]
  rw [refined_appendix_zeta_fourier_pole ((by norm_num only : (51 : ℝ) ≤ 53).trans hS) hcontrols,
    Complex.ofReal_re]
  change _ + (c / 2 * G S + ∫ y, (w y / (1 - Real.exp (-2 * y))) * d y ∂μ) = _
  rw [hsplit, hbaseval]
  change _ = _ + ((2 + c / 2) * G S + refinedAppendixJump * Real.exp (-S / 2) + ∫ y, q y * d y ∂μ)
  dsimp only [w, μ]
  ring

/-- The real zeta explicit identity at its archimedean constant gives the
required lower bound for the continuous Appendix A test. The input bounds
control the zero sum and the weighted remainder. -/
theorem refined_appendix_zeta_lower_of_identity {X Z : ℝ} (hX : 0 < X) (hS : 53 ≤ Real.log X)
    (hZ : Z ≤ 0.38)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2))
    (hidentity :
      (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            refinedAppendixZetaTest (Real.log X) (Real.log m)) =
        (AnalyticNumberTheory.General.fourierLaplace
                (fun y ↦ (refinedAppendixZetaTest (Real.log X) y : ℂ))
                (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re +
            refinedAppendixZetaGamma ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi)
              (Real.log X) -
          Z) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  have hr := refined_appendix_gamma_residual_le hS refined_zeta_digamma_constant_le hcontrols hsize
  have hlo := (abs_le.mp hr).1
  have hroot : Real.exp (Real.log X / 2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX, div_eq_mul_inv, one_div]
  rw [hidentity, refined_appendix_gamma_pole_eq hS (by norm_num only) hcontrols hsize, hroot]
  linarith only [hlo, hZ]

end PseudoPrime.PrimeTestBounds.MillerRabin
