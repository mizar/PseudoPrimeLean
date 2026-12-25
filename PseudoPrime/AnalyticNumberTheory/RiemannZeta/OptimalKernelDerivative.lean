/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelDecay
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Differentiating the histogram Fourier transform -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Local coordinates in a valid histogram bin yield points of the
unit interval, including at the two outer endpoints. -/
theorem bin_point_mem {i : ℕ} (hi : i ∈ Finset.range 48) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    binPoint i u ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (i : ℝ) + 1 ≤ 48 := by
    have he := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [Nat.cast_add_one, Nat.cast_ofNat] at he
    exact he
  rw [binPoint, Set.mem_Icc]
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) (by norm_num only)
  · linarith only [h, hu.2]

/-- The affine bin parametrization is continuous in its local coordinate. -/
theorem bin_point_cont (i : ℕ) : Continuous (binPoint i) := by
  exact (continuous_const.add continuous_id').div_const 48

/-- The histogram average respects inequalities on the support.
All bin weights are nonnegative and the inner integrals are oriented. -/
theorem sample_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ g x) : sampleMean f ≤ sampleMean g := by
  unfold sampleMean
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact
    intervalIntegral.integral_mono_on zero_le_one
      ((hf.comp (bin_point_cont i)).intervalIntegrable 0 1)
      ((hg.comp (bin_point_cont i)).intervalIntegrable 0 1) (fun _ hu ↦ h _ (bin_point_mem hi hu))

/-- The average of a constant is itself by the mass normalization. -/
theorem sample_const (c : ℝ) : sampleMean (fun _ ↦ c) = c := by
  simp only [sampleMean, intervalIntegral.integral_const, sub_zero, one_smul, ← Finset.sum_mul,
    bin_mass_real]
  ring

/-- A scalar coefficient commutes with the bin integral and sum. -/
theorem sample_mul (a : ℝ) (f : ℝ → ℝ) : sampleMean (fun x ↦ a * f x) = a * sampleMean f := by
  simp only [sampleMean, intervalIntegral.integral_const_mul, mul_left_comm _ a, ← Finset.mul_sum,
    mul_div_assoc]

/-- Under a uniform derivative bound of one, differentiate the
frequency integral on a single bin using dominated differentiation. -/
private theorem bin_frequency (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |g x| ≤ 1) (t : ℝ) {i : ℕ}
    (hi : i ∈ Finset.range 48) :
    HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..1, f (s * binPoint i u))
      (∫ u in (0 : ℝ)..1, g (t * binPoint i u) * binPoint i u) t := by
  have hc (s : ℝ) : Continuous fun u ↦ s * binPoint i u := continuous_const.mul (bin_point_cont i)
  refine
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u ↦
        f (s * binPoint i u)) (F' := fun s u ↦ g (s * binPoint i u) * binPoint i u) (bound :=
        fun _ ↦ (1 : ℝ)) (s := Set.univ) Filter.univ_mem
        (Filter.Eventually.of_forall fun s ↦ (hf.comp (hc s)).aestronglyMeasurable)
        ((hf.comp (hc t)).intervalIntegrable 0 1)
        (((hg.comp (hc t)).mul (bin_point_cont i)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u hu s _ ↦ ?_) (continuous_const.intervalIntegrable 0 1)
        (Filter.Eventually.of_forall fun u _ s _ ↦ ?_)).2
  · rw [Set.uIoc_of_le zero_le_one] at hu
    have hx := bin_point_mem hi (Set.Ioc_subset_Icc_self hu)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left hx.1 (hb _)).trans hx.2
  · simpa only [one_mul, Function.comp_def] using
      (hd (s * binPoint i u)).comp s ((hasDerivAt_id' s).mul_const (binPoint i u))

/-- Differentiation of a histogram transform inserts the sample
coordinate into the derivative of its test function. -/
theorem sample_frequency (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |g x| ≤ 1) (t : ℝ) :
    HasDerivAt (fun s ↦ sampleMean (fun x ↦ f (s * x))) (sampleMean (fun x ↦ g (t * x) * x)) t := by
  unfold sampleMean
  refine
    HasDerivAt.div_const
      (HasDerivAt.fun_sum (A := fun i s ↦ (binMass i : ℝ) * ∫ u in (0 : ℝ)..1, f (s * binPoint i u))
        ?_)
      100000
  exact fun i hi ↦ (bin_frequency f g hf hg hd hb t hi).const_mul _

/-- The derivative of the squared amplitude is the sum of the two
coordinate derivatives, with the cosine derivative contributing a minus. -/
theorem difference_kernel_hasDeriv (t : ℝ) :
    HasDerivAt differenceKernel
      (2 *
        (sampleMean (fun x ↦ Real.sin (t * x)) * sampleMean (fun x ↦ Real.cos (t * x) * x) -
          sampleMean (fun x ↦ Real.cos (t * x)) * sampleMean (fun x ↦ Real.sin (t * x) * x)))
      t := by
  have hc :=
    sample_frequency Real.cos (fun x ↦ -Real.sin x) Real.continuous_cos Real.continuous_sin.neg
      Real.hasDerivAt_cos
      (fun x ↦ by
        rw [abs_neg]; exact Real.abs_sin_le_one x)
      t
  have hs :=
    sample_frequency Real.sin Real.cos Real.continuous_sin Real.continuous_cos Real.hasDerivAt_sin
      Real.abs_cos_le_one t
  have he (x : ℝ) : -Real.sin (t * x) * x = -1 * (Real.sin (t * x) * x) := by ring
  simp only [he, sample_mul] at hc
  convert (hc.pow 2).add (hs.pow 2) using 1
  · funext x
    exact difference_kernel_eq x
  · ring

/-- Differentiability at every frequency follows from the explicit
formula, including at zero without division by the frequency. -/
theorem difference_kernel_differentiable : Differentiable ℝ differenceKernel := by
  exact fun t ↦ (difference_kernel_hasDeriv t).differentiableAt

/-- Bounding each bin by its upper endpoint gives a first moment
below one half. This suffices for the small-frequency derivative. -/
theorem sample_id_le : sampleMean (fun x ↦ x) ≤ 1 / 2 := by
  have hm : (∑ i ∈ Finset.range 48, binMass i * (i + 1)) ≤ 2400000 := by decide +kernel
  have he := (Nat.cast_le (α := ℝ)).mpr hm
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
  have hi (i : ℕ) : (∫ u in (0 : ℝ)..1, binPoint i u) ≤ (i + 1 : ℝ) / 48 := by
    have h :=
      intervalIntegral.integral_mono_on zero_le_one
        ((bin_point_cont i).intervalIntegrable 0 1 (μ := MeasureTheory.volume))
        ((continuous_const (y := (i + 1 : ℝ) / 48)).intervalIntegrable 0 1)
        (fun _ hu ↦ div_le_div_of_nonneg_right (add_le_add_right hu.2 _) (by norm_num only))
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  unfold sampleMean
  apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 100000)).mpr
  refine
    (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hi i) (Nat.cast_nonneg (binMass i))).trans
      ?_
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith only [he]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
