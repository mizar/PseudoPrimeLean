/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AngularConvolutionTests
public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCKernelIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourier tests for the Appendix C single-pair estimate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The convolution density on the whole line, zero below the origin.
The closed polynomial formula is used only on its original support. -/
@[expose]
noncomputable def pairSupportedDensity (v : ℝ) : ℝ :=
  if 0 ≤ v then pairKernelDensity v else 0

/-- The supported density agrees with convolution on the real line. -/
theorem pair_supported_density_eq_conv (v : ℝ) :
    pairSupportedDensity v = ∫ x : ℝ, pairKernelOneSided x * pairKernelOneSided (v - x) := by
  by_cases hv : 0 ≤ v
  · rw [pairSupportedDensity, ite_eq_left hv, pair_kernel_one_sided_conv hv]
  · rw [pairSupportedDensity, ite_eq_right hv, pair_kernel_one_sided_conv_zero (le_of_not_ge hv)]

/-- The two shifted convolution terms of the even test are the direct
and reflected contributions in the single-pair explicit formula. -/
@[expose]
noncomputable def pairSignedTest (S y : ℝ) : ℝ :=
  (pairSupportedDensity (S + y) + pairSupportedDensity (S - y)) / 2

private theorem pair_signed_test_eq (S : ℝ) :
    pairSignedTest S = splineSignedTest pairKernelOneSided S := by
  funext y
  simp only [pairSignedTest, pair_supported_density_eq_conv, splineSignedTest]

private theorem pair_supported_density_integrable :
    MeasureTheory.Integrable pairSupportedDensity := by
  rw [show
      pairSupportedDensity = (fun v ↦ ∫ x : ℝ, pairKernelOneSided x * pairKernelOneSided (v - x))
      from funext pair_supported_density_eq_conv]
  exact
    pair_kernel_one_sided_integrable.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      pair_kernel_one_sided_integrable

private theorem pair_supported_density_cont : Continuous pairSupportedDensity := by
  have hc : Continuous pairKernelDensity := by
    unfold pairKernelDensity
    fun_prop
  unfold pairSupportedDensity
  refine Continuous.if ?_ hc continuous_const
  intro x hx
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx
  simp only [hx, pairKernelDensity, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]

/-- The signed test is continuous, even, and integrable on the real line. -/
theorem pair_signed_test_regular (S : ℝ) :
    Continuous (pairSignedTest S) ∧
      Function.Even (pairSignedTest S) ∧ MeasureTheory.Integrable (pairSignedTest S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ((pair_supported_density_cont.comp (continuous_const.add continuous_id)).add
            (pair_supported_density_cont.comp (continuous_const.sub continuous_id))).div_const
        _
  · rw [pair_signed_test_eq]
    exact spline_signed_test_even _ _
  · have hpos : MeasureTheory.Integrable (fun y ↦ pairSupportedDensity (S + y)) := by
      have h :=
        (MeasureTheory.measurePreserving_add_right MeasureTheory.volume
              S).integrable_comp_of_integrable
          pair_supported_density_integrable
      change MeasureTheory.Integrable (fun y ↦ pairSupportedDensity (y + S)) at h
      simpa only [add_comm S] using h
    have hneg : MeasureTheory.Integrable (fun y ↦ pairSupportedDensity (S - y)) := by
      have h :=
        (MeasureTheory.Measure.measurePreserving_neg
              (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrable_comp_of_integrable
          hpos
      change MeasureTheory.Integrable (fun y ↦ pairSupportedDensity (S + -y)) at h
      simpa only [sub_eq_add_neg] using h
    exact (hpos.add hneg).div_const _

/-- The unshifted autocorrelation is continuous, even, and integrable. -/
theorem pair_correlation_regular :
    Continuous pairKernelCorrelation ∧
      Function.Even pairKernelCorrelation ∧ MeasureTheory.Integrable pairKernelCorrelation := by
  have hn : MeasureTheory.Integrable (fun x ↦ pairKernelOneSided (-x)) :=
    (MeasureTheory.Measure.measurePreserving_neg
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrable_comp_of_integrable
      pair_kernel_one_sided_integrable
  have hb : BddAbove (Set.range fun x ↦ ‖pairKernelOneSided x‖) :=
    ⟨25000,
      Set.forall_mem_range.mpr fun x ↦ by
        simpa only [Real.norm_eq_abs] using pair_kernel_one_sided_abs_le x⟩
  have h :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hn
      pair_kernel_one_sided_continuous
  have he :
    pairKernelCorrelation =
      (fun x ↦ ∫ y : ℝ, pairKernelOneSided (-y) * pairKernelOneSided (x - y)) :=
    funext fun x ↦ (pair_kernel_correlation_conv x).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact h
  · exact pair_kernel_correlation_even
  · rw [he]
    exact
      hn.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) pair_kernel_one_sided_integrable

/-- The autocorrelation transforms to the nonnegative squared magnitude
of the one-sided kernel at each angular frequency. -/
theorem pair_correlation_fourier (t : ℝ) :
    splineAngularFourier pairKernelCorrelation t =
      (‖splineAngularFourier pairKernelOneSided t‖ ^ 2 : ℝ) := by
  simpa only [pair_kernel_correlation_conv] using
    spline_angular_correlation pair_kernel_one_sided_integrable t

/-- The signed test transforms to the real part of the modulated square.
The frequency is angular, so the translation phase is at `S * t`. -/
theorem pair_signed_test_fourier (S t : ℝ) :
    splineAngularFourier (pairSignedTest S) t =
      (splineSignedFrequency pairKernelOneSided S t : ℂ) := by
  rw [pair_signed_test_eq]
  exact spline_signed_test_fourier pair_kernel_one_sided_integrable S t

/-- For any summable weighted list of real zero ordinates, the
autocorrelation dominates the negated signed test. Multiplicities can
be supplied as nonnegative weights. -/
theorem pair_weighted_zero_sum_le {ι : Type*} (γ : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S : ℝ)
    (hm : Summable (fun i ↦ w i * ‖splineAngularFourier pairKernelOneSided (γ i)‖ ^ 2)) :
    -(∑' i, w i * (splineAngularFourier (pairSignedTest S) (γ i)).re) ≤
      ∑' i, w i * (splineAngularFourier pairKernelCorrelation (γ i)).re := by
  simpa only [pair_signed_test_eq, pair_kernel_correlation_conv] using
    spline_weighted_test_zero_sum_le γ w hw pair_kernel_one_sided_integrable S hm

private noncomputable def complexLaplaceMoment (z : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ k * Complex.exp (-z * x)

private theorem laplace_moment_norm {z : ℂ} {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ‖complexLaplaceMoment z k x‖ = x ^ k * Real.exp (-z.re * x) := by
  simp only [complexLaplaceMoment, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private theorem laplace_moment_integrable {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    MeasureTheory.IntegrableOn (complexLaplaceMoment z k) (Set.Ioi 0) := by
  have hc : Continuous (complexLaplaceMoment z k) := by
    unfold complexLaplaceMoment
    fun_prop
  refine (Analysis.exponential_moment_integrable hz k).mono' hc.aestronglyMeasurable ?_
  apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall fun _ hx ↦ (laplace_moment_norm hx.le k).le

private theorem laplace_moment_vanishes {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    Filter.Tendsto (complexLaplaceMoment z k) Filter.atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) z.re hz
  simp only [Real.rpow_natCast] at h
  exact h.congr' ((Filter.eventually_ge_atTop 0).mono fun _ hx ↦ (laplace_moment_norm hx k).symm)

private theorem laplace_moment_deriv (z : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (complexLaplaceMoment z (k + 1))
      (((k + 1 : ℕ) : ℂ) * complexLaplaceMoment z k x - z * complexLaplaceMoment z (k + 1) x)
      x := by
  have h₁ := (Complex.ofRealCLM.hasDerivAt (x := x)).pow (k + 1)
  have h₂ := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)).cexp
  refine (h₁.mul h₂).congr_deriv ?_
  simp only [complexLaplaceMoment, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one,
    Nat.add_sub_cancel, Pi.pow_apply]
  ring

private theorem laplace_moment (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), complexLaplaceMoment z k x) = (k.factorial : ℂ) / z ^ (k + 1) := by
  have hn : z ≠ 0 := fun h ↦ hz.ne' (by rw [h, Complex.zero_re])
  induction k with
  | zero =>
    simp only [complexLaplaceMoment, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
      Nat.zero_add, pow_one]
    rw [integral_exp_mul_complex_Ioi (by simpa only [Complex.neg_re] using neg_neg_of_pos hz)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
  | succ k ih =>
    have ha := (laplace_moment_integrable hz k).const_mul (((k + 1 : ℕ) : ℂ))
    have hb := (laplace_moment_integrable hz (k + 1)).const_mul z
    have h :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x (_ : x ∈ Set.Ici (0 : ℝ)) ↦ laplace_moment_deriv z k x) (ha.sub hb)
        (laplace_moment_vanishes hz (k + 1))
    have hzero : complexLaplaceMoment z (k + 1) 0 = 0 := by
      simp only [complexLaplaceMoment, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero _), zero_mul]
    rw [hzero, sub_zero, MeasureTheory.integral_sub ha hb, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ih] at h
    apply (eq_div_iff (pow_ne_zero _ hn)).mpr
    let I := ∫ x in Set.Ioi (0 : ℝ), complexLaplaceMoment z (k + 1) x
    change I * z ^ (k + 1 + 1) = _
    calc
      _ = (z * I) * z ^ (k + 1) := by
        rw [pow_succ z (k + 1)]; ring
      _ = _ := by
        change ((z * ∫ x in Set.Ioi (0 : ℝ), complexLaplaceMoment z (k + 1) x) * z ^ (k + 1)) = _
        rw [← sub_eq_zero.mp h, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn), Nat.factorial_succ,
          Nat.cast_mul]

/-- The rational symbol of the one-sided exponential polynomial.
The angular frequency appears in the denominator `7/4 + i t`. -/
noncomputable def pairFourierSymbol (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 9,
    (pairKernelCoeff k : ℂ) / (((7 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ (k + 2)

/-- The angular transform of the one-sided kernel is the finite
Laplace-moment symbol from the paper. -/
theorem pair_kernel_fourier_symbol (t : ℝ) :
    splineAngularFourier pairKernelOneSided t = pairFourierSymbol t := by
  let z : ℂ := ((7 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hz : 0 < z.re := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    norm_num only
  have h (x : ℝ) :
    Complex.exp ((-(x * t) : ℝ) * Complex.I) * (pairKernel x : ℂ) =
      ∑ k ∈ Finset.range 9,
        ((pairKernelCoeff k : ℂ) / ((k + 1).factorial : ℂ)) * complexLaplaceMoment z (k + 1) x := by
    simp only [pairKernel, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sum]
    rw [← mul_assoc, ← Complex.exp_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_ratCast, complexLaplaceMoment]
    have he : ((-(x * t) : ℝ) : ℂ) * Complex.I + ((-(7 / 4 : ℝ)) : ℂ) * (x : ℂ) = -z * x := by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        z]
      ring
    rw [Complex.ofReal_neg (7 / 4 : ℝ), he]
    ring
  rw [spline_angular_integral]
  have he :
    (fun x : ℝ ↦ Complex.exp ((-(x * t) : ℝ) * Complex.I) * (pairKernelOneSided x : ℂ)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun x ↦ Complex.exp ((-(x * t) : ℝ) * Complex.I) * (pairKernel x : ℂ)) := by
    funext x
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp only [pairKernelOneSided, Set.indicator_of_mem hx]
    · simp only [pairKernelOneSided, Set.indicator_of_notMem hx, Complex.ofReal_zero, mul_zero]
  rw [he, MeasureTheory.integral_indicator measurableSet_Ioi]
  simp only [h, pairFourierSymbol]
  rw [MeasureTheory.integral_finsetSum _
      (fun k _ ↦ (laplace_moment_integrable hz (k + 1)).const_mul _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, laplace_moment z hz (k + 1), ← mul_div_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast (Nat.factorial_ne_zero (k + 1)))]

/-- The input transform has inverse-square decay in the angular
frequency. The denominator of every term has at least two powers. -/
theorem pair_kernel_fourier_decay (t : ℝ) :
    ‖splineAngularFourier pairKernelOneSided t‖ ≤ 25000 / (1 + t ^ 2) := by
  let z : ℂ := ((7 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hz : ‖z‖ ^ 2 = (7 / 4 : ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add, add_zero, pow_two]
  have h1 : 1 ≤ ‖z‖ := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [hz, one_pow]
    linarith only [sq_nonneg t]
  have hcoeff := (Rat.cast_lt (K := ℝ)).mpr pair_kernel_coeff_abs_sum
  simp only [Rat.cast_sum, Rat.cast_abs, Rat.cast_ofNat] at hcoeff
  rw [pair_kernel_fourier_symbol, pairFourierSymbol]
  change ‖∑ k ∈ Finset.range 9, (pairKernelCoeff k : ℂ) / z ^ (k + 2)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div, Complex.norm_ratCast, norm_pow]
  calc
    _ ≤ ∑ k ∈ Finset.range 9, |(pairKernelCoeff k : ℝ)| / (1 + t ^ 2) := by
      refine
        Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_left (abs_nonneg _) (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
            ?_
      have h2 : 1 + t ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [hz]
        exact add_le_add (by norm_num only) le_rfl
      exact h2.trans (pow_le_pow_right₀ h1 (Nat.le_add_left 2 k))
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hcoeff.le (add_nonneg zero_le_one (sq_nonneg _))

/-- Both spectra have the same integrable inverse-fourth-power
majorant, with the sign of the modulated spectrum left unrestricted. -/
theorem pair_test_fourier_decay (S t : ℝ) :
    ‖splineAngularFourier (pairSignedTest S) t‖ ≤ (25000 / (1 + t ^ 2)) ^ 2 ∧
      ‖splineAngularFourier pairKernelCorrelation t‖ ≤ (25000 / (1 + t ^ 2)) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (pair_kernel_fourier_decay t) 2
  rw [pair_signed_test_fourier, pair_correlation_fourier, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact ⟨(abs_spline_signed_frequency_le pairKernelOneSided S t).trans h, h⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
