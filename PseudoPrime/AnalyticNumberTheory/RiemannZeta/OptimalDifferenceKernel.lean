/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogIntegral

/-! # Cosine transform of the histogram difference law -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Sample the ith bin at local coordinate u in the unit interval.
This uses the unshifted histogram on [0,1]. -/
@[expose]
noncomputable def binPoint (i : ℕ) (u : ℝ) : ℝ :=
  (i + u) / 48

/-- Integrate a test function against one copy of the histogram.
Each of the 48 uniform conditional means receives its normalized weight. -/
@[expose]
noncomputable def sampleMean (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range 48, (binMass i : ℝ) * ∫ u in (0 : ℝ)..1, f (binPoint i u)) / 100000

/-- Average a bivariate function over two independent histogram
samples. Sum and difference kernels both use this product law. -/
@[expose]
noncomputable def samplePair (f : ℝ → ℝ → ℝ) : ℝ :=
  binMean fun i j ↦ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (binPoint i u) (binPoint j v)

/-- Integrate each factor in its own coordinate, then multiply the
two finite sums. This uses no assumption on the signs of the factors. -/
theorem sample_pair_mul (f g : ℝ → ℝ) :
    samplePair (fun x y ↦ f x * g y) = sampleMean f * sampleMean g := by
  simp only [samplePair, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    sampleMean, binMean, div_mul_div_comm, Finset.sum_mul_sum]
  rw [show (100000 : ℝ) * 100000 = 10 ^ 10 by norm_num only]
  apply congrArg (fun x : ℝ ↦ x / 10 ^ 10)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Addition of two separated products commutes with the inner
integral by continuity of each factor in the free coordinate. -/
private theorem unit_pair_add (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a u * b v + c u * d v) =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a u * b v) +
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, c u * d v := by
  have h (u : ℝ) :
    (∫ v in (0 : ℝ)..1, a u * b v + c u * d v) =
      (∫ v in (0 : ℝ)..1, a u * b v) + ∫ v in (0 : ℝ)..1, c u * d v :=
    intervalIntegral.integral_add
      (((continuous_const (y := a u)).mul hb).intervalIntegrable (0 : ℝ) 1 (μ :=
        MeasureTheory.volume))
      (((continuous_const (y := c u)).mul hd).intervalIntegrable (0 : ℝ) 1)
  simp only [h]
  simp only [intervalIntegral.integral_const_mul]
  exact
    intervalIntegral.integral_add
      ((ha.mul (continuous_const (y := ∫ v in (0 : ℝ)..1, b v))).intervalIntegrable 0 1)
      ((hc.mul (continuous_const (y := ∫ v in (0 : ℝ)..1, d v))).intervalIntegrable 0 1)

/-- Two continuous separated terms contribute the sum of the two
products of one-dimensional means. Apply this to trigonometric sums. -/
theorem sample_pair_add (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    samplePair (fun x y ↦ a x * b y + c x * d y) =
      sampleMean a * sampleMean b + sampleMean c * sampleMean d := by
  have h (i : ℕ) : Continuous (binPoint i) := (continuous_const.add continuous_id').div_const 48
  rw [← sample_pair_mul, ← sample_pair_mul, samplePair, samplePair, samplePair, ← bin_mean_add]
  apply congrArg binMean
  funext i j
  exact unit_pair_add _ _ _ _ (ha.comp (h i)) (hb.comp (h j)) (hc.comp (h i)) (hd.comp (h j))

/-- Integrating against the difference law is the same as evaluating
the product mean on the subtraction map. -/
theorem difference_pair (f : ℝ → ℝ) : differenceAverage f = samplePair (fun x y ↦ f (x - y)) := by
  simp only [differenceAverage, samplePair, binPoint, sub_div]

/-- The original window uses the sum law translated by 0.624783.
Convert both bin coordinates to the unshifted sample convention. -/
theorem density_pair (f : ℝ → ℝ) :
    densityAverage f = samplePair (fun x y ↦ f (x + y - 0.624783)) := by
  have h (i j : ℕ) (u v : ℝ) : binShift (i + j) u v = binPoint i u + binPoint j v - 0.624783 := by
    rw [bin_shift_affine, binOffset, Nat.cast_add, binPoint, binPoint]
    ring
  simp only [densityAverage, cellAverage, h, samplePair]

/-- Cosine transform of the difference law. Its nonnegativity and
its role as the amplitude of the sum law follow from independence. -/
@[expose]
noncomputable def differenceKernel (t : ℝ) : ℝ :=
  differenceAverage fun x ↦ Real.cos (t * x)

/-- The cosine transform of the difference is the squared modulus
of the single-sample characteristic function in real coordinates. -/
theorem difference_kernel_eq (t : ℝ) :
    differenceKernel t =
      sampleMean (fun x ↦ Real.cos (t * x)) ^ 2 + sampleMean (fun x ↦ Real.sin (t * x)) ^ 2 := by
  rw [differenceKernel, difference_pair]
  simp only [mul_sub, Real.cos_sub, sq]
  have ht : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc := Real.continuous_cos.comp ht
  have hs := Real.continuous_sin.comp ht
  exact sample_pair_add _ _ _ _ hc hc hs hs

/-- Every real frequency has a nonnegative difference kernel,
since both squared coordinates are nonnegative. -/
theorem difference_kernel_nonneg (t : ℝ) : 0 ≤ differenceKernel t := by
  rw [difference_kernel_eq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The mean of the negative sine has the opposite sign.
Negation passes through both the integral and the finite sum. -/
private theorem sample_mean_neg (f : ℝ → ℝ) : sampleMean (-f) = -sampleMean f := by
  simp only [sampleMean, Pi.neg_apply, intervalIntegral.integral_neg, mul_neg,
    Finset.sum_neg_distrib, neg_div]

/-- Undo the translation before evaluating the cosine coordinate
of the sum law by the addition theorem. -/
theorem density_cos_sum (t : ℝ) :
    densityAverage (fun r ↦ Real.cos (t * (r + 0.624783))) =
      sampleMean (fun x ↦ Real.cos (t * x)) ^ 2 - sampleMean (fun x ↦ Real.sin (t * x)) ^ 2 := by
  have ht : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc := Real.continuous_cos.comp ht
  have hs := Real.continuous_sin.comp ht
  rw [density_pair]
  simp only [sub_add_cancel]
  simpa only [Function.comp_def, Pi.neg_apply, sample_mean_neg, neg_mul, mul_add, Real.cos_add,
    sub_eq_add_neg, sq] using sample_pair_add _ _ _ _ hc hc hs.neg hs

/-- The sine coordinate of the unshifted sum is twice the product
of the cosine and sine means of a single sample. -/
theorem density_sin_sum (t : ℝ) :
    densityAverage (fun r ↦ Real.sin (t * (r + 0.624783))) =
      2 * sampleMean (fun x ↦ Real.cos (t * x)) * sampleMean (fun x ↦ Real.sin (t * x)) := by
  have ht : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc := Real.continuous_cos.comp ht
  have hs := Real.continuous_sin.comp ht
  rw [density_pair]
  simp only [sub_add_cancel, mul_add, Real.sin_add]
  have h := sample_pair_add _ _ _ _ hs hc hc hs
  simp only [Function.comp_def] at h
  rw [h]
  ring

/-- The norm of the two averaged coordinates equals the difference
kernel. This is the real form of the squared characteristic function. -/
theorem density_amplitude (t : ℝ) :
    densityAverage (fun r ↦ Real.cos (t * (r + 0.624783))) ^ 2 +
        densityAverage (fun r ↦ Real.sin (t * (r + 0.624783))) ^ 2 =
      differenceKernel t ^ 2 := by
  rw [density_cos_sum, density_sin_sum, difference_kernel_eq]
  ring

/-- A phase shift can only decrease the absolute cosine projection.
The orthogonal sine projection accounts for the missing square. -/
private theorem projection_le (a b z : ℝ) :
    (Real.cos z * a + -Real.sin z * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq z
  have he :
    (Real.cos z * a + -Real.sin z * b) ^ 2 + (Real.sin z * a + Real.cos z * b) ^ 2 =
      a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) he.le

/-- A cosine at any phase averaged on the original shifted window
is bounded by the nonnegative difference kernel at its frequency. -/
theorem density_cos_le (t b : ℝ) :
    |densityAverage (fun r ↦ Real.cos (b + t * r))| ≤ differenceKernel t := by
  let z := b - t * 0.624783
  have he (r : ℝ) :
    Real.cos (b + t * r) =
      Real.cos z * Real.cos (t * (r + 0.624783)) + -Real.sin z * Real.sin (t * (r + 0.624783)) := by
    rw [show b + t * r = z + t * (r + 0.624783) by
        unfold z; ring,
      Real.cos_add, neg_mul, sub_eq_add_neg]
  have ht : Continuous fun r : ℝ ↦ t * (r + 0.624783) :=
    continuous_const.mul (continuous_id'.add continuous_const)
  have hc : Continuous fun r : ℝ ↦ Real.cos z * Real.cos (t * (r + 0.624783)) :=
    continuous_const.mul (Real.continuous_cos.comp ht)
  have hs : Continuous fun r : ℝ ↦ -Real.sin z * Real.sin (t * (r + 0.624783)) :=
    continuous_const.mul (Real.continuous_sin.comp ht)
  simp only [he]
  rw [density_average_add (fun x y ↦ hc.intervalIntegrable x y)
      (fun x y ↦ hs.intervalIntegrable x y),
    density_average_mul, density_average_mul]
  apply (sq_le_sq₀ (abs_nonneg _) (difference_kernel_nonneg t)).mp
  rw [sq_abs, ← density_amplitude]
  exact projection_le _ _ _

/-- A uniform absolute bound of one survives integration in a local
coordinate because the integration interval has length one. -/
private theorem unit_abs_le {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ 1) : |∫ x in (0 : ℝ)..1, f x| ≤ 1 := by
  have hn (x : ℝ) (_ : x ∈ Set.uIoc (0 : ℝ) 1) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact h x
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hn

/-- The difference kernel never exceeds one. Bound each unit square
and then use the exact normalization of the 48 weights. -/
theorem difference_kernel_le (t : ℝ) : differenceKernel t ≤ 1 := by
  apply le_trans _ (bin_mean_const 1).le
  unfold differenceKernel differenceAverage binMean
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (le_abs_self _).trans (unit_abs_le fun _ ↦ unit_abs_le fun _ ↦ Real.abs_cos_le_one _)

/-- Changing the orientation of the window does not change the
kernel because cosine is even. -/
theorem difference_kernel_neg (t : ℝ) : differenceKernel (-t) = differenceKernel t := by
  simp only [differenceKernel, neg_mul, Real.cos_neg]

/-- The normalization is attained at frequency zero, where all
phases are equal and each conditional integral equals one. -/
theorem difference_kernel_zero : differenceKernel 0 = 1 := by
  simp only [differenceKernel, differenceAverage, zero_mul, Real.cos_zero,
    intervalIntegral.integral_const, sub_zero, one_smul, bin_mean_const]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
