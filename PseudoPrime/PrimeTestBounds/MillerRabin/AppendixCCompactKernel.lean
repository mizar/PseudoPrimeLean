/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCFourier
import PseudoPrime.Analysis.ExponentialAbsoluteIntegral
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact approximants of the Appendix C input kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def compactKernelCoeff (R : ℝ) (j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) * Real.exp (-(7 / 4 : ℝ) * ((j : ℝ) * R))

/-- The tenth compensated difference of the one-sided kernel at
spacing `R`. The exponential factors cancel the common exponential,
leaving the tenth difference of a degree-nine polynomial in the tail. -/
noncomputable def pairCompactKernel (R x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 11, compactKernelCoeff R j * pairKernelOneSided (x - (j : ℝ) * R)

private theorem pair_power_diff_zero (R x : ℝ) (hR : 0 < R) {m : ℕ} (hm : m < 10) :
    (∑ j ∈ Finset.range 11,
        ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) * (x - (j : ℝ) * R) ^ m) =
      0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hm) (-x / R)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, mul_one] at h
  have hex (j : ℕ) : x - (j : ℝ) * R = -R * (-x / R + (j : ℝ)) := by
    rw [mul_add, ← mul_div_assoc, neg_mul_neg, mul_comm R x, mul_div_cancel_right₀ _ hR.ne']
    ring
  simp only [hex, mul_pow]
  rw [show
      (∑ j ∈ Finset.range 11,
          ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) * ((-R) ^ m * (-x / R + (j : ℝ)) ^ m)) =
        (-R) ^ m *
          (∑ j ∈ Finset.range 11,
            ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) * (-x / R + (j : ℝ)) ^ m)
      by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [h, mul_zero]

private theorem compact_kernel_tail_term {R x : ℝ} {j : ℕ} (hx : (j : ℝ) * R < x) :
    compactKernelCoeff R j * pairKernelOneSided (x - (j : ℝ) * R) =
      Real.exp (-(7 / 4 : ℝ) * x) *
        (((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) *
          ∑ i ∈ Finset.range 9,
            (pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ) * (x - (j : ℝ) * R) ^ (i + 1)) := by
  rw [pairKernelOneSided,
    Set.indicator_of_mem (show x - (j : ℝ) * R ∈ Set.Ioi 0 from sub_pos.mpr hx), pairKernel,
    compactKernelCoeff]
  rw [mul_mul_mul_comm, ← mul_assoc, mul_assoc ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)), ←
    Real.exp_add]
  rw [show -(7 / 4 : ℝ) * (x - (j : ℝ) * R) + -(7 / 4 : ℝ) * ((j : ℝ) * R) = -(7 / 4 : ℝ) * x by
      ring]
  ring

/-- The compensated kernel vanishes to the right of `10 R`. -/
theorem pair_compact_kernel_right {R x : ℝ} (hR : 0 < R) (hx : 10 * R < x) :
    pairCompactKernel R x = 0 := by
  have he (j : ℕ) (hj : j ∈ Finset.range 11) :=
    compact_kernel_tail_term
      (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          hR.le)
        hx)
  unfold pairCompactKernel
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
  have hsum :
    (∑ j ∈ Finset.range 11,
        ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) *
          ∑ i ∈ Finset.range 9,
            (pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ) * (x - (j : ℝ) * R) ^ (i + 1)) =
      0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hdegree : i + 1 < 10 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
    have e (j : ℕ) :
      ((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) *
          ((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ) * (x - (j : ℝ) * R) ^ (i + 1)) =
        ((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ)) *
          (((-1 : ℝ) ^ (10 - j) * ((10 : ℕ).choose j : ℝ)) * (x - (j : ℝ) * R) ^ (i + 1)) := by
      ring
    simp only [e, ← Finset.mul_sum, pair_power_diff_zero R x hR hdegree, mul_zero]
  rw [hsum, mul_zero]

/-- The compensated kernel remains zero at nonpositive arguments. -/
theorem pair_compact_kernel_left {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ 0) :
    pairCompactKernel R x = 0 := by
  unfold pairCompactKernel
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h : x - (j : ℝ) * R ∉ Set.Ioi (0 : ℝ) :=
    not_lt_of_ge (sub_nonpos.mpr (hx.trans (mul_nonneg (Nat.cast_nonneg _) hR)))
  simp only [pairKernelOneSided, Set.indicator_of_notMem h, mul_zero]

/-- Between zero and the first shifted copy, the compact approximation
equals the original one-sided kernel exactly. -/
theorem pair_compact_kernel_agrees {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ R) :
    pairCompactKernel R x = pairKernelOneSided x := by
  unfold pairCompactKernel
  rw [Finset.sum_eq_single 0]
  · norm_num only [compactKernelCoeff, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, one_mul, sub_zero]
  · intro j _ hj
    have hle : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj)
    have h : x - (j : ℝ) * R ∉ Set.Ioi (0 : ℝ) :=
      not_lt_of_ge (sub_nonpos.mpr (hx.trans (le_mul_of_one_le_left hR hle)))
    simp only [pairKernelOneSided, Set.indicator_of_notMem h, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by decide))).elim

/-- The compact kernel is continuous and integrable and has support
contained in the closed interval from zero to `10 R`. -/
theorem pair_compact_kernel_regular {R : ℝ} (hR : 0 < R) :
    Continuous (pairCompactKernel R) ∧
      MeasureTheory.Integrable (pairCompactKernel R) ∧ HasCompactSupport (pairCompactKernel R) := by
  have hc : Continuous (pairCompactKernel R) := by
    unfold pairCompactKernel
    exact
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul
          (pair_kernel_one_sided_continuous.comp (continuous_id.sub continuous_const))
  have hs : Function.support (pairCompactKernel R) ⊆ Set.Icc 0 (10 * R) := by
    intro x hx
    exact
      ⟨le_of_not_gt (fun h ↦ hx (pair_compact_kernel_left hR.le h.le)),
        le_of_not_gt (fun h ↦ hx (pair_compact_kernel_right hR h))⟩
  have hk : HasCompactSupport (pairCompactKernel R) :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦ Function.notMem_support.mp (fun h ↦ hx (hs h))
  exact ⟨hc, hc.integrable_of_hasCompactSupport hk, hk⟩

private theorem compact_kernel_coeff_abs (R : ℝ) (j : ℕ) :
    |compactKernelCoeff R j| =
      ((10 : ℕ).choose j : ℝ) * Real.exp (-(7 / 4 : ℝ) * ((j : ℝ) * R)) := by
  simp only [compactKernelCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Real.exp_pos _).le]

private theorem compact_kernel_choose_sum :
    (∑ j ∈ Finset.range 11, ((10 : ℕ).choose j : ℝ)) = 1024 := by
  exact_mod_cast (Nat.sum_range_choose 10)

private theorem compact_kernel_fourier_eq (R t : ℝ) :
    splineAngularFourier (pairCompactKernel R) t =
      ∑ j ∈ Finset.range 11,
        (compactKernelCoeff R j : ℂ) *
          (Complex.exp ((-((j : ℝ) * R) * t : ℝ) * Complex.I) *
            splineAngularFourier pairKernelOneSided t) := by
  let f (j : ℕ) (x : ℝ) := pairKernelOneSided (x + -((j : ℝ) * R))
  have hi (j : ℕ) : MeasureTheory.Integrable (f j) :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume
          (-((j : ℝ) * R))).integrable_comp_of_integrable
      pair_kernel_one_sided_integrable
  have he (x : ℝ) :
    Complex.exp ((-(x * t) : ℝ) * Complex.I) * (pairCompactKernel R x : ℂ) =
      ∑ j ∈ Finset.range 11,
        (compactKernelCoeff R j : ℂ) *
          (Complex.exp ((-(x * t) : ℝ) * Complex.I) * (f j x : ℂ)) := by
    simp only [pairCompactKernel, sub_eq_add_neg, f, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [spline_angular_integral]
  simp only [he]
  rw [MeasureTheory.integral_finsetSum _
      (fun j _ ↦ (spline_angular_integrable (hi j) t).const_mul _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, ← spline_angular_integral]
  exact
    congrArg ((compactKernelCoeff R j : ℂ) * ·)
      (spline_angular_translate pairKernelOneSided (-((j : ℝ) * R)) t)

/-- Every compact approximation has the same inverse-square frequency
majorant, independent of the cut-off spacing. -/
theorem pair_compact_kernel_fourier_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖splineAngularFourier (pairCompactKernel R) t‖ ≤ (1024 * 25000 : ℝ) / (1 + t ^ 2) := by
  rw [compact_kernel_fourier_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, one_mul,
    compact_kernel_coeff_abs]
  calc
    _ ≤ ∑ j ∈ Finset.range 11, ((10 : ℕ).choose j : ℝ) * (25000 / (1 + t ^ 2)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have he : Real.exp (-(7 / 4 : ℝ) * ((j : ℝ) * R)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) (mul_nonneg (Nat.cast_nonneg _) hR))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (pair_kernel_fourier_decay t)
    _ = _ := by rw [← Finset.sum_mul, compact_kernel_choose_sum, mul_div_assoc]

private theorem compact_kernel_decay_term {R x : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    |compactKernelCoeff R j * pairKernelOneSided (x - (j : ℝ) * R)| ≤
      ((10 : ℕ).choose j : ℝ) * (25000 * Real.exp (-(3 / 4 : ℝ) * x)) := by
  let s := (j : ℝ) * R
  by_cases hs : 0 < x - s
  · have ha := pair_kernel_abs_decay hs.le
    rw [abs_mul, compact_kernel_coeff_abs, pairKernelOneSided,
      Set.indicator_of_mem (show x - (j : ℝ) * R ∈ Set.Ioi 0 from hs)]
    refine
      (mul_le_mul_of_nonneg_left ha (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans ?_
    change _ * Real.exp (-(7 / 4 : ℝ) * s) * (25000 * Real.exp (-(3 / 4 : ℝ) * (x - s))) ≤ _
    rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_assoc ((10 : ℕ).choose j : ℝ) 25000]
    apply
      mul_le_mul_of_nonneg_left _
        (mul_nonneg (Nat.cast_nonneg _) (by norm_num only : (0 : ℝ) ≤ 25000))
    apply Real.exp_le_exp.mpr
    have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hR
    linarith only [hs0]
  · rw [pairKernelOneSided, Set.indicator_of_notMem (show x - (j : ℝ) * R ∉ Set.Ioi 0 from hs),
      mul_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num only) (Real.exp_pos _).le)

/-- The compact kernels obey a common exponential envelope on the
positive half-line, matching the decay rate used for the prime sums. -/
theorem pair_compact_kernel_abs_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |pairCompactKernel R x| ≤ (1024 * 25000 : ℝ) * Real.exp (-(3 / 4 : ℝ) * x) := by
  unfold pairCompactKernel
  refine
    ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ compact_kernel_decay_term hR j)).trans_eq
      ?_
  rw [← Finset.sum_mul, compact_kernel_choose_sum, mul_assoc]

/-- Adding one to the natural index gives a positive real cutoff, so
the agreement, regularity and majorant estimates also apply at index zero. -/
private theorem compact_cutoff_pos (n : ℕ) : 0 < (n : ℝ) + 1 := by
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos

/-- The compact kernels converge pointwise, with eventual equality
at each fixed spatial argument. -/
theorem pair_compact_kernel_tendsto (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ pairCompactKernel ((n : ℝ) + 1) x) Filter.atTop
      (nhds (pairKernelOneSided x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge x
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact
    (pair_compact_kernel_agrees (compact_cutoff_pos n).le
        (hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))).symm

private noncomputable def compactKernelMajorant (x : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun y ↦ (1024 * 25000 : ℝ) * Real.exp (-(3 / 4 : ℝ) * y)) x

private theorem compact_kernel_majorant_integrable :
    MeasureTheory.Integrable compactKernelMajorant :=
  MeasureTheory.IntegrableOn.integrable_indicator
    (by
      have h := Analysis.exponential_moment_integrable (by norm_num only : (0 : ℝ) < 3 / 4) 0
      simp only [pow_zero, one_mul] at h
      exact h.const_mul _)
    measurableSet_Ioi

private theorem compact_kernel_majorant_le (x : ℝ) : compactKernelMajorant x ≤ 1024 * 25000 := by
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · rw [compactKernelMajorant, Set.indicator_of_mem hx]
    exact
      mul_le_of_le_one_right (by norm_num only)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) hx.le))
  · rw [compactKernelMajorant, Set.indicator_of_notMem hx]
    norm_num only

private theorem compact_kernel_le_majorant {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |pairCompactKernel R x| ≤ compactKernelMajorant x := by
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · simpa only [compactKernelMajorant, Set.indicator_of_mem hx] using
      pair_compact_kernel_abs_le hR x
  · simp only [compactKernelMajorant, Set.indicator_of_notMem hx,
      pair_compact_kernel_left hR (le_of_not_gt hx), abs_zero, le_refl]

/-- The angular Fourier transforms of the compact kernels converge
pointwise to the transform of the input kernel. -/
theorem pair_compact_fourier_tendsto (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ splineAngularFourier (pairCompactKernel ((n : ℝ) + 1)) t)
      Filter.atTop (nhds (splineAngularFourier pairKernelOneSided t)) := by
  simp only [spline_angular_integral]
  refine
    MeasureTheory.tendsto_integral_of_dominated_convergence compactKernelMajorant (fun n ↦ ?_)
      compact_kernel_majorant_integrable (fun n ↦ ?_) ?_
  · have hc : Continuous (fun x : ℝ ↦ Complex.exp ((-(x * t) : ℝ) * Complex.I)) := by fun_prop
    exact
      (hc.mul
          (Complex.continuous_ofReal.comp
            (pair_compact_kernel_regular (compact_cutoff_pos n)).1)).aestronglyMeasurable
  · exact
      Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact compact_kernel_le_majorant (compact_cutoff_pos n).le x
  · exact
      Filter.Eventually.of_forall fun x ↦
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (pair_compact_kernel_tendsto x)).const_mul
          _

private theorem compact_kernel_product_tendsto {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hi : MeasureTheory.Integrable (fun x ↦ compactKernelMajorant (a x))) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ, pairCompactKernel ((n : ℝ) + 1) (a x) * pairCompactKernel ((n : ℝ) + 1) (b x))
      Filter.atTop (nhds (∫ x : ℝ, pairKernelOneSided (a x) * pairKernelOneSided (b x))) := by
  refine
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ (1024 * 25000 : ℝ) * compactKernelMajorant (a x)) (fun n ↦ ?_) (hi.const_mul _)
      (fun n ↦ ?_) ?_
  · have h := (pair_compact_kernel_regular (compact_cutoff_pos n)).1
    exact ((h.comp ha).mul (h.comp hb)).aestronglyMeasurable
  · exact
      Filter.Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        rw [mul_comm ((1024 * 25000 : ℝ))]
        have h₁ := compact_kernel_le_majorant (compact_cutoff_pos n).le (a x)
        have h₂ :=
          (compact_kernel_le_majorant (compact_cutoff_pos n).le (b x)).trans
            (compact_kernel_majorant_le _)
        exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · exact
      Filter.Eventually.of_forall fun x ↦
        (pair_compact_kernel_tendsto (a x)).mul (pair_compact_kernel_tendsto (b x))

/-- The compact autocorrelations converge at each spatial argument. -/
theorem pair_compact_correlation_tendsto (v : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ x : ℝ, pairCompactKernel ((n : ℝ) + 1) (-x) * pairCompactKernel ((n : ℝ) + 1) (v - x))
      Filter.atTop (nhds (pairKernelCorrelation v)) := by
  rw [← pair_kernel_correlation_conv]
  exact
    compact_kernel_product_tendsto continuous_neg (continuous_const.sub continuous_id)
      ((MeasureTheory.Measure.measurePreserving_neg
            MeasureTheory.volume).integrable_comp_of_integrable
        compact_kernel_majorant_integrable)

/-- The compact signed tests converge pointwise to the Appendix C test. -/
theorem pair_compact_signed_tendsto (S v : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ splineSignedTest (pairCompactKernel ((n : ℝ) + 1)) S v) Filter.atTop
      (nhds (pairSignedTest S v)) := by
  have h (y : ℝ) :=
    compact_kernel_product_tendsto continuous_id
      (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ y - x))
      compact_kernel_majorant_integrable
  simpa only [splineSignedTest, pairSignedTest, pair_supported_density_eq_conv, id_eq,
    Pi.sub_apply] using ((h (S + v)).add (h (S - v))).div_const (2 : ℝ)

/-- The autocorrelation of the compact input kernel. -/
noncomputable def pairCompactCorrelation (R v : ℝ) : ℝ :=
  ∫ x : ℝ, pairCompactKernel R (-x) * pairCompactKernel R (v - x)

private theorem compact_conv_regular {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    let u (v : ℝ) := ∫ x : ℝ, f x * g (v - x)
    Continuous u ∧ HasCompactSupport u := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  exact
    ⟨hgc.continuous_convolution_right L (hf.integrable_of_hasCompactSupport hfc).locallyIntegrable
        hg,
      hfc.convolution L hgc⟩

/-- A compact autocorrelation is continuous, even, and has compact support. -/
theorem pair_compact_correlation_regular {R : ℝ} (hR : 0 < R) :
    Continuous (pairCompactCorrelation R) ∧
      Function.Even (pairCompactCorrelation R) ∧ HasCompactSupport (pairCompactCorrelation R) := by
  obtain ⟨hc, _, hs⟩ := pair_compact_kernel_regular hR
  have hneg : HasCompactSupport (fun x ↦ pairCompactKernel R (-x)) :=
    hs.comp_homeomorph (Homeomorph.neg ℝ)
  obtain ⟨hc', hs'⟩ := compact_conv_regular (hc.comp continuous_neg) hc hneg hs
  refine ⟨hc', ?_, hs'⟩
  intro v
  unfold pairCompactCorrelation
  rw [←
    MeasureTheory.integral_add_right_eq_self
      (fun x : ℝ ↦ pairCompactKernel R (-x) * pairCompactKernel R (-v - x)) (-v)]
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show -(x + -v) = v - x by ring, show -v - (x + -v) = -x by ring]
      exact mul_comm _ _

/-- The signed test from a compact kernel has the regularity required
by the compact explicit formula. -/
theorem pair_compact_signed_regular {R : ℝ} (hR : 0 < R) (S : ℝ) :
    Continuous (splineSignedTest (pairCompactKernel R) S) ∧
      Function.Even (splineSignedTest (pairCompactKernel R) S) ∧
      HasCompactSupport (splineSignedTest (pairCompactKernel R) S) := by
  obtain ⟨hc, _, hs⟩ := pair_compact_kernel_regular hR
  obtain ⟨hc', hs'⟩ := compact_conv_regular hc hc hs hs
  refine
    ⟨((hc'.comp (continuous_const.add continuous_id)).add
            (hc'.comp (continuous_const.sub continuous_id))).div_const
        _,
      spline_signed_test_even _ _, ?_⟩
  have hpos := hs'.comp_homeomorph (Homeomorph.addLeft S)
  have hneg := hs'.comp_homeomorph (Homeomorph.subLeft S)
  exact (hpos.add hneg).mul_right

/-- Both compact transforms have a common inverse-fourth majorant. -/
theorem pair_compact_tests_fourier_le {R : ℝ} (hR : 0 < R) (S t : ℝ) :
    ‖splineAngularFourier (pairCompactCorrelation R) t‖ ≤ ((1024 * 25000 : ℝ) / (1 + t ^ 2)) ^ 2 ∧
      ‖splineAngularFourier (splineSignedTest (pairCompactKernel R) S) t‖ ≤
        ((1024 * 25000 : ℝ) / (1 + t ^ 2)) ^ 2 := by
  have hi := (pair_compact_kernel_regular hR).2.1
  have hm := pow_le_pow_left₀ (norm_nonneg _) (pair_compact_kernel_fourier_le hR.le t) 2
  unfold pairCompactCorrelation
  rw [spline_angular_correlation hi, spline_signed_test_fourier hi, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact ⟨hm, (abs_spline_signed_frequency_le _ _ _).trans hm⟩

/-- The compact spectra converge at each angle to the original spectra. -/
theorem pair_compact_tests_fourier_tendsto (S t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ splineAngularFourier (pairCompactCorrelation ((n : ℝ) + 1)) t)
        Filter.atTop (nhds (splineAngularFourier pairKernelCorrelation t)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ splineAngularFourier (splineSignedTest (pairCompactKernel ((n : ℝ) + 1)) S) t)
        Filter.atTop (nhds (splineAngularFourier (pairSignedTest S) t)) := by
  have hi (n : ℕ) := (pair_compact_kernel_regular (compact_cutoff_pos n)).2.1
  have h := pair_compact_fourier_tendsto t
  constructor
  · have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.norm.pow 2)
    change
      Filter.Tendsto
        (fun n : ℕ ↦ ((‖splineAngularFourier (pairCompactKernel ((n : ℝ) + 1)) t‖ ^ 2 : ℝ) : ℂ))
        Filter.atTop (nhds ((‖splineAngularFourier pairKernelOneSided t‖ ^ 2 : ℝ) : ℂ)) at h'
    have hEq (n : ℕ) :
      splineAngularFourier (pairCompactCorrelation ((n : ℝ) + 1)) t =
        (‖splineAngularFourier (pairCompactKernel ((n : ℝ) + 1)) t‖ ^ 2 : ℝ) :=
      spline_angular_correlation (hi n) t
    simpa only [hEq, pair_correlation_fourier] using h'
  · have h' := (h.pow 2).const_mul (Complex.exp ((S * t : ℝ) * Complex.I))
    have hr := Complex.continuous_re.continuousAt.tendsto.comp h'
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    change
      Filter.Tendsto (fun n : ℕ ↦ (splineSignedFrequency (pairCompactKernel ((n : ℝ) + 1)) S t : ℂ))
        Filter.atTop (nhds (splineSignedFrequency pairKernelOneSided S t : ℂ)) at hc
    simpa only [spline_signed_test_fourier (hi _), pair_signed_test_fourier] using hc

private theorem compact_kernel_abs_decay {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |pairCompactKernel R x| ≤ (1024 * 25000 : ℝ) * Real.exp (-(3 / 4 : ℝ) * |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact pair_compact_kernel_abs_le hR x
  · rw [pair_compact_kernel_left hR hx, abs_zero]
    exact mul_nonneg (by norm_num only) (Real.exp_pos _).le

private theorem compact_product_decay {R : ℝ} (hR : 0 ≤ R) (v x y : ℝ) (hv : |v| ≤ |x| + |y|) :
    |pairCompactKernel R x * pairCompactKernel R y| ≤
      ((1024 * 25000 : ℝ) ^ 2 * Real.exp (-(5 / 8 : ℝ) * |v|)) * Real.exp (-(1 / 8 : ℝ) * |x|) := by
  rw [abs_mul]
  refine
    (mul_le_mul (compact_kernel_abs_decay hR x) (compact_kernel_abs_decay hR y) (abs_nonneg _)
          (mul_nonneg (by norm_num only) (Real.exp_pos _).le)).trans
      ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_two, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith only [hv, abs_nonneg y])

private theorem compact_test_integral_decay (v : ℝ) (f : ℝ → ℝ)
    (hf :
      ∀ x,
        |f x| ≤
          ((1024 * 25000 : ℝ) ^ 2 * Real.exp (-(5 / 8 : ℝ) * |v|)) *
            Real.exp (-(1 / 8 : ℝ) * |x|)) :
    |∫ x : ℝ, f x| ≤ (16 * (1024 * 25000 : ℝ) ^ 2) * Real.exp (-(5 / 8 : ℝ) * |v|) := by
  have hb :=
    (Analysis.integrable_exp_neg_mul_abs (by norm_num only : (0 : ℝ) < 1 / 8)).const_mul
      ((1024 * 25000 : ℝ) ^ 2 * Real.exp (-(5 / 8 : ℝ) * |v|))
  have hi :=
    MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ abs_nonneg (f x)) hb
      (Filter.Eventually.of_forall hf)
  have hn := MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume) f
  simp only [Real.norm_eq_abs] at hn
  refine (hn.trans hi).trans_eq ?_
  rw [MeasureTheory.integral_const_mul,
    Analysis.integral_exp_neg_mul_abs (by norm_num only : (0 : ℝ) < 1 / 8)]
  ring

/-- The compact tests have uniform exponential decay with exponent
five eighths, which dominates the prime-power sums. -/
theorem pair_compact_tests_decay {R : ℝ} (hR : 0 ≤ R) (S v : ℝ) :
    |pairCompactCorrelation R v| ≤ (16 * (1024 * 25000 : ℝ) ^ 2) * Real.exp (-(5 / 8 : ℝ) * |v|) ∧
      |splineSignedTest (pairCompactKernel R) S v| ≤
        ((16 * (1024 * 25000 : ℝ) ^ 2) * Real.exp ((5 / 8 : ℝ) * |S|)) *
          Real.exp (-(5 / 8 : ℝ) * |v|) := by
  constructor
  · apply compact_test_integral_decay
    intro x
    have hx : |v| ≤ |-x| + |v - x| := by
      rw [abs_neg]
      simpa only [show x + (v - x) = v by ring] using abs_add_le x (v - x)
    simpa only [abs_neg] using compact_product_decay hR v (-x) (v - x) hx
  · let M : ℝ := 16 * (1024 * 25000 : ℝ) ^ 2
    have h (y : ℝ) :
      |∫ x : ℝ, pairCompactKernel R x * pairCompactKernel R (y - x)| ≤
        M * Real.exp (-(5 / 8 : ℝ) * |y|) :=
      compact_test_integral_decay y _
        (fun x ↦
          compact_product_decay hR y x (y - x)
            (by simpa only [show x + (y - x) = y by ring] using abs_add_le x (y - x)))
    have he (y : ℝ) (hy : |v| ≤ |S| + |y|) :
      M * Real.exp (-(5 / 8 : ℝ) * |y|) ≤
        (M * Real.exp ((5 / 8 : ℝ) * |S|)) * Real.exp (-(5 / 8 : ℝ) * |v|) := by
      rw [mul_assoc M, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num only [M])
      exact Real.exp_le_exp.mpr (by linarith only [hy])
    have h₁ : |v| ≤ |S| + |S + v| := by
      simpa only [abs_neg, show -S + (S + v) = v by ring] using abs_add_le (-S) (S + v)
    have h₂ : |v| ≤ |S| + |S - v| := by
      simpa only [abs_neg, show -S + (S - v) = -v by ring] using abs_add_le (-S) (S - v)
    rw [splineSignedTest, abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
    exact
      (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num only)).trans
        ((div_le_div_of_nonneg_right (add_le_add ((h _).trans (he _ h₁)) ((h _).trans (he _ h₂)))
              (by norm_num only)).trans_eq
          (by ring))

end PseudoPrime.PrimeTestBounds.MillerRabin
