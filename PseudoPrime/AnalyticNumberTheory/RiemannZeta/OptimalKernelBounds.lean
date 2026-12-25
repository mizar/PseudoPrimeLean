/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelDerivative

/-! # Pointwise error bounds for the spectral kernel -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Nonnegative integrands give nonnegative means since the support
lies in the unit interval. -/
private theorem sample_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) : 0 ≤ sampleMean f := by
  exact (sample_const 0).ge.trans (sample_mono continuous_const hf h)

/-- The first moment bounds any sample average dominated by c x
on the unit interval, for a nonnegative coefficient c. -/
private theorem sample_le_half {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ c * x) : sampleMean f ≤ c * (1 / 2) := by
  have he := sample_mono (g := fun x ↦ c * x) hf (continuous_const.mul continuous_id') h
  rw [sample_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left sample_id_le hc)

/-- The first moment bounds both Fourier derivatives uniformly.
Apply the one-sided comparison to both signs of the integrand. -/
private theorem sample_weight_abs {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    |sampleMean (fun x ↦ f x * x)| ≤ 1 / 2 := by
  have h (g : ℝ → ℝ) (hg : Continuous g) (hu : ∀ x, g x ≤ 1) :
    sampleMean (fun x ↦ g x * x) ≤ 1 / 2 := by
    simpa only [one_mul] using
      sample_le_half (f := fun x ↦ g x * x) (hg.mul continuous_id') zero_le_one
        (fun x hx ↦ mul_le_mul_of_nonneg_right (hu x) hx.1)
  apply abs_le.mpr
  refine ⟨?_, h f hf (fun x ↦ (le_abs_self _).trans (hb x))⟩
  have he := h (fun x ↦ -f x) hf.neg (fun x ↦ (neg_le_abs _).trans (hb x))
  simp only [show ∀ x : ℝ, -f x * x = -1 * (f x * x)
        by
        intro x
        ring,
    sample_mul] at he
  linarith only [he]

/-- Write the derivative in terms of two ordinary means and their
first moments. The determinant form permits separate endpoint bounds. -/
theorem difference_kernel_deriv (t : ℝ) :
    deriv differenceKernel t =
      2 *
        (sampleMean (fun x ↦ Real.sin (t * x)) * sampleMean (fun x ↦ Real.cos (t * x) * x) -
          sampleMean (fun x ↦ Real.cos (t * x)) * sampleMean (fun x ↦ Real.sin (t * x) * x)) := by
  exact (difference_kernel_hasDeriv t).deriv

/-- Bound the determinant by the sum of the absolute values of its
terms. Each weighted coordinate is bounded by the first moment. -/
private theorem determinant_bound {a b c d : ℝ} (hc : |c| ≤ 1 / 2) (hd : |d| ≤ 1 / 2) :
    |2 * (b * c - a * d)| ≤ |a| + |b| := by
  rw [abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have h := abs_sub (b * c) (a * d)
  rw [abs_mul, abs_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left hc (abs_nonneg b),
    mul_le_mul_of_nonneg_left hd (abs_nonneg a)]

/-- The derivative is bounded by twice the amplitude of one draw.
Both coordinates are controlled by the square root of the kernel. -/
theorem kernel_deriv_sqrt (t : ℝ) :
    |deriv differenceKernel t| ≤ 2 * Real.sqrt (differenceKernel t) := by
  have ht : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc : Continuous fun x ↦ Real.cos (t * x) := Real.continuous_cos.comp ht
  have hs : Continuous fun x ↦ Real.sin (t * x) := Real.continuous_sin.comp ht
  rw [difference_kernel_deriv, difference_kernel_eq, two_mul (Real.sqrt _)]
  apply
    (determinant_bound (sample_weight_abs hc (fun x ↦ Real.abs_cos_le_one _))
        (sample_weight_abs hs (fun x ↦ Real.abs_sin_le_one _))).trans
  exact
    add_le_add (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- For positive frequencies the variation estimate gives the
derivative envelope used in the logarithmically weighted tail. -/
theorem kernel_deriv_tail {t : ℝ} (ht : 0 < t) : |deriv differenceKernel t| ≤ 14 / t := by
  have h := Real.sqrt_le_sqrt (difference_kernel_tail ht)
  rw [Real.sqrt_div (by norm_num only), Real.sqrt_sq ht.le,
    show Real.sqrt 49 = 7 by norm_num only] at h
  refine (kernel_deriv_sqrt t).trans ?_
  exact (mul_le_mul_of_nonneg_left h two_pos.le).trans_eq (by ring)

/-- At low frequency both coordinates entering the determinant are
nonnegative. Each product is at most t/2, so their difference costs t/2. -/
private theorem small_determinant {a b c d t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) (t * (1 / 2))) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) (t * (1 / 2))) : |2 * (b * c - a * d)| ≤ t := by
  have h₁ := (mul_le_of_le_one_right hb.1 hc.2).trans hb.2
  have h₂ := (mul_le_of_le_one_left hd.1 ha.2).trans hd.2
  exact
    abs_le.mpr
      ⟨by linarith only [h₂, mul_nonneg hb.1 hc.1], by linarith only [h₁, mul_nonneg ha.1 hd.1]⟩

/-- For small frequencies the average of a nonnegative function
and its first moment both obey the same upper bound on [0,1]. -/
private theorem sample_small {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (hu : sampleMean f ≤ b) :
    sampleMean f ∈ Set.Icc 0 b ∧ sampleMean (fun x ↦ f x * x) ∈ Set.Icc 0 b := by
  have hc : Continuous fun x ↦ f x * x := hf.mul continuous_id'
  refine ⟨⟨sample_nonneg hf h, hu⟩, sample_nonneg hc (fun x hx ↦ mul_nonneg (h x hx) hx.1), ?_⟩
  exact (sample_mono hc hf (fun x hx ↦ mul_le_of_le_one_right (h x hx) hx.2)).trans hu

/-- Below unit frequency the derivative vanishes at least linearly.
Use positivity of sine and cosine and the first-moment bound. -/
theorem kernel_deriv_small {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |deriv differenceKernel t| ≤ t := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : t * x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 hx.1, (mul_le_of_le_one_right ht.1 hx.2).trans ht.2⟩
  have hu : Continuous fun x : ℝ ↦ t * x := continuous_const.mul continuous_id'
  have hc : Continuous fun x ↦ Real.cos (t * x) := Real.continuous_cos.comp hu
  have hs : Continuous fun x ↦ Real.sin (t * x) := Real.continuous_sin.comp hu
  have ha :=
    sample_small hc
      (fun x hx ↦
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith only [(h x hx).1, Real.pi_gt_three], by
            linarith only [(h x hx).2, Real.pi_gt_three]⟩)
      ((sample_mono hc continuous_const (fun x _ ↦ Real.cos_le_one _)).trans_eq (sample_const 1))
  have hb :=
    sample_small hs
      (fun x hx ↦
        Real.sin_nonneg_of_nonneg_of_le_pi (h x hx).1
          (by linarith only [(h x hx).2, Real.pi_gt_three]))
      (sample_le_half hs ht.1 (fun x hx ↦ Real.sin_le (h x hx).1))
  rw [difference_kernel_deriv]
  exact small_determinant ha.1 hb.1 ha.2 hb.2

/-- Integrate the lower derivative bound by monotonicity of F(t)+t²/2.
This controls the discrepancy from the unit cutoff on the first interval. -/
theorem kernel_gap_small {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |differenceKernel t - 1| ≤ t ^ 2 / 2 := by
  let f := fun x : ℝ ↦ differenceKernel x + x ^ 2 / 2
  have hd (x : ℝ) : HasDerivAt f (deriv differenceKernel x + x) x := by
    convert
      (difference_kernel_differentiable x).hasDerivAt.add
        (((hasDerivAt_id' x).pow 2).div_const 2) using
      1
    ring
  have hf : Differentiable ℝ f := fun x ↦ (hd x).differentiableAt
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    linarith only [(abs_le.mp (kernel_deriv_small (interior_subset hx))).1]
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  change differenceKernel 0 + 0 ^ 2 / 2 ≤ differenceKernel t + t ^ 2 / 2 at he
  rw [difference_kernel_zero] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (difference_kernel_le t))]
  linarith only [he]

/-- The two pieces of the Stieltjes correction have c = 1 before
the cutoff and c = 0 after it. Differentiate the quotient away from zero. -/
theorem kernel_quotient_deriv (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ (differenceKernel x - c) / x)
      ((deriv differenceKernel t * t - (differenceKernel t - c)) / t ^ 2) t := by
  have h :=
    ((difference_kernel_differentiable t).hasDerivAt.sub_const c).div (hasDerivAt_id' t) ht.ne'
  rw [mul_one] at h
  exact h

/-- Before the cutoff, differentiating the correction (F-1)/t costs
at most 3/2. The quadratic gap cancels both inverse powers. -/
theorem kernel_quotient_small {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    |deriv (fun x ↦ (differenceKernel x - 1) / x) t| ≤ 3 / 2 := by
  have h := Set.Ioc_subset_Icc_self ht
  rw [(kernel_quotient_deriv 1 ht.1).deriv, abs_div, abs_of_pos (pow_pos ht.1 2),
    div_le_iff₀ (pow_pos ht.1 2)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos ht.1]
  linarith only [mul_le_mul_of_nonneg_right (kernel_deriv_small h) ht.1.le, kernel_gap_small h]

/-- The derivative of the tail F/t is integrable even with a
logarithmic weight. This pointwise majorant uses the two decay bounds. -/
theorem kernel_quotient_tail {t : ℝ} (ht : 0 < t) :
    |deriv (fun x ↦ differenceKernel x / x) t| ≤ 14 / t ^ 2 + 49 / t ^ 4 := by
  have hd := (kernel_quotient_deriv 0 ht).deriv
  simp only [sub_zero] at hd
  rw [hd, abs_div, abs_of_pos (pow_pos ht 2)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul, abs_of_pos ht, abs_of_nonneg (difference_kernel_nonneg t), add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (le_div_iff₀ ht).mp (kernel_deriv_tail ht)
  · rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring, ← div_div]
    exact div_le_div_of_nonneg_right (difference_kernel_tail ht) (sq_nonneg _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
