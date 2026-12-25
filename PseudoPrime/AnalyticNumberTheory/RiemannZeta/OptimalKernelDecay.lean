/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDifferenceKernel

/-! # Quadratic decay of the histogram difference kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The total jump size in mass units includes the left endpoint
and the final drop to zero. Check the 48 changes by integer reduction. -/
private theorem mass_variation :
    (∑ i ∈ Finset.range 48, |(binMass i : ℝ) - binMass (i + 1)|) + binMass 0 = 6656 := by
  have h : (∑ i ∈ Finset.range 48, |(binMass i : ℤ) - binMass (i + 1)|) + binMass 0 = 6656 := by
    decide +kernel
  have he := congrArg (Int.cast : ℤ → ℝ) h
  simpa only [Int.cast_add, Int.cast_sum, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat] using he

/-- Discrete integration by parts moves each cell increment onto
the adjacent weights. The coefficient to the right of bin 47 vanishes. -/
private theorem mass_parts (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 48, (binMass i : ℝ) * (f (i + 1) - f i)) =
      (∑ i ∈ Finset.range 48, ((binMass i : ℝ) - binMass (i + 1)) * f (i + 1)) -
        binMass 0 * f 0 := by
  have h := Finset.sum_range_sub (fun i ↦ (binMass i : ℝ) * f i) 48
  rw [show binMass 48 = 0 by decide +kernel, Nat.cast_zero, zero_mul] at h
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at h ⊢
  linear_combination h

/-- A primitive bounded by B contributes at most 6656 B before
normalizing the histogram. Bound each jump by its absolute value. -/
private theorem mass_parts_le (f : ℕ → ℝ) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |∑ i ∈ Finset.range 48, (binMass i : ℝ) * (f (i + 1) - f i)| ≤ 6656 * B := by
  rw [mass_parts, ← mass_variation, add_mul, Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hf _) (Nat.cast_nonneg _)

/-- Integrate a scaled derivative in the local coordinate of one bin.
The factor 48 converts the primitive back to the original coordinate. -/
private theorem sample_increment (f g : ℝ → ℝ) (t : ℝ) (hd : ∀ x, HasDerivAt f (t * g x) x)
    (hg : Continuous g) (i : ℕ) :
    t * (∫ u in (0 : ℝ)..1, g (binPoint i u)) =
      48 * (f ((↑(i + 1 : ℕ) : ℝ) / 48) - f (i / 48)) := by
  have hp (u : ℝ) : HasDerivAt (binPoint i) (1 / 48) u :=
    ((hasDerivAt_id' u).const_add (i : ℝ)).div_const 48
  have hh (u : ℝ) : HasDerivAt (fun v ↦ 48 * f (binPoint i v)) (t * g (binPoint i u)) u := by
    convert ((hd (binPoint i u)).comp u (hp u)).const_mul (48 : ℝ) using 1
    · rfl
    ring
  have hc : Continuous (binPoint i) := continuous_iff_continuousAt.mpr fun u ↦ (hp u).continuousAt
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hh u)
      ((continuous_const.mul (hg.comp hc)).intervalIntegrable 0 1)]
  simp only [binPoint, Nat.cast_add_one, add_zero, mul_sub]

/-- The normalized density has variation 3.19488. A bounded primitive
therefore controls the frequency times the corresponding sample mean. -/
theorem sample_mean_decay (f g : ℝ → ℝ) (t : ℝ) {B : ℝ} (hd : ∀ x, HasDerivAt f (t * g x) x)
    (hg : Continuous g) (hf : ∀ x, |f x| ≤ B) : |t * sampleMean g| ≤ 3.19488 * B := by
  have he :
    t * sampleMean g =
      48 * (∑ i ∈ Finset.range 48, (binMass i : ℝ) * (f ((↑(i + 1 : ℕ) : ℝ) / 48) - f (i / 48))) /
        100000 := by
    rw [sampleMean, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
    apply congrArg (fun x : ℝ ↦ x / 100000)
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, sample_increment f g t hd hg, mul_left_comm]
  rw [he, abs_div, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 48),
    abs_of_pos (by norm_num only : (0 : ℝ) < 100000)]
  linarith only [mass_parts_le (fun i ↦ f (i / 48)) (fun i ↦ hf _)]

/-- A real linear combination of cosine and sine is the derivative
of the rotated combination, after extracting the frequency t. -/
private theorem rotated_deriv (a b t x : ℝ) :
    HasDerivAt (fun y ↦ a * Real.sin (t * y) - b * Real.cos (t * y))
      (t * (a * Real.cos (t * x) + b * Real.sin (t * x))) x := by
  have h := (hasDerivAt_id' x).const_mul t
  convert
    (((Real.hasDerivAt_sin (t * x)).comp x h).const_mul a).sub
      (((Real.hasDerivAt_cos (t * x)).comp x h).const_mul b) using
    1
  · rfl
  ring

/-- The norm of the coefficients bounds the primitive independently
of t. Complete the square using the orthogonal combination. -/
private theorem rotated_bound (a b x : ℝ) :
    |a * Real.sin x - b * Real.cos x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have he :
    (a * Real.sin x - b * Real.cos x) ^ 2 + (a * Real.cos x + b * Real.sin x) ^ 2 =
      a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq x
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans he.le

/-- Continuous linear combinations pass through the single sample
mean, first on each bin and then through the normalized finite sum. -/
private theorem sample_linear (f g : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    sampleMean (fun x ↦ a * f x + b * g x) = a * sampleMean f + b * sampleMean g := by
  have h (i : ℕ) : Continuous (binPoint i) := (continuous_const.add continuous_id').div_const 48
  have hi (i : ℕ) :
    (∫ u in (0 : ℝ)..1, a * f (binPoint i u) + b * g (binPoint i u)) =
      a * (∫ u in (0 : ℝ)..1, f (binPoint i u)) + b * ∫ u in (0 : ℝ)..1, g (binPoint i u) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact
      intervalIntegral.integral_add (((hf.comp (h i)).intervalIntegrable 0 1).const_mul a)
        (((hg.comp (h i)).intervalIntegrable 0 1).const_mul b)
  simp only [sampleMean, hi, mul_add, Finset.sum_add_distrib, add_div, mul_left_comm _ a,
    mul_left_comm _ b, ← Finset.mul_sum, mul_div_assoc]

/-- Project in the direction of the two sample means. Its average
is the kernel and its primitive is bounded by the square root of the kernel. -/
theorem kernel_sqrt_decay (t : ℝ) :
    |t * differenceKernel t| ≤ 3.19488 * Real.sqrt (differenceKernel t) := by
  let a := sampleMean (fun x ↦ Real.cos (t * x))
  let b := sampleMean (fun x ↦ Real.sin (t * x))
  have ht : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc : Continuous fun x ↦ Real.cos (t * x) := Real.continuous_cos.comp ht
  have hs : Continuous fun x ↦ Real.sin (t * x) := Real.continuous_sin.comp ht
  have h :=
    sample_mean_decay _ _ t (rotated_deriv a b t)
      ((continuous_const.mul hc).add (continuous_const.mul hs)) (fun x ↦ rotated_bound a b (t * x))
  rw [sample_linear _ _ a b hc hs] at h
  rw [difference_kernel_eq]
  change |t * (a ^ 2 + b ^ 2)| ≤ 3.19488 * Real.sqrt (a ^ 2 + b ^ 2)
  simpa only [sq] using h

/-- The exact variation constant gives a quadratic decay bound
uniformly in the frequency, including zero without division. -/
theorem difference_kernel_decay (t : ℝ) : t ^ 2 * differenceKernel t ≤ 3.19488 ^ 2 := by
  rcases (difference_kernel_nonneg t).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact sq_nonneg _
  have he := pow_le_pow_left₀ (abs_nonneg _) (kernel_sqrt_decay t) 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h.le, sq (differenceKernel t), ← mul_assoc] at he
  exact le_of_mul_le_mul_right he h

/-- On positive frequencies the kernel satisfies the requested
tail envelope with numerator 49, with room to spare. -/
theorem difference_kernel_tail {t : ℝ} (ht : 0 < t) : differenceKernel t ≤ 49 / t ^ 2 := by
  rw [le_div_iff₀ (pow_pos ht 2), mul_comm]
  exact (difference_kernel_decay t).trans (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
