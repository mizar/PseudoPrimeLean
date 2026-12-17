/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSource
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixCosine

/-! # A second compact solution from spectral positivity -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The real angular transform of an even compact source is twice
its cosine moment at zero. Values beyond R vanish by hypothesis. -/
theorem BandSource.cosine {f : ℝ → ℝ} {R : ℝ} (h : BandSource f R) (a : ℝ) :
    (splineAngularFourier f a).re = 2 * bandMoment f Real.cos a R 0 := by
  rw [angular_fourier_even_cos f h.2.1 h.compact h.2.2.1, Complex.ofReal_re, bandMoment,
    intervalIntegral.integral_of_le h.1]
  apply congrArg (fun x : ℝ ↦ 2 * x)
  apply
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 R ⊆ Set.Ioi 0 from fun _ hy ↦ hy.1)
  intro y hy
  have hyR : R < y := lt_of_not_ge fun hh ↦ hy.2 ⟨hy.1, hh⟩
  rw [h.2.2.2 y (hyR.trans_le (le_abs_self y)), zero_mul]

/-- The real part of the angular transform is continuous for an
integrable input. This gives both one-sided limits at the root. -/
theorem angular_re_continuous {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) :
    Continuous (fun t ↦ (splineAngularFourier f t).re) := by
  have h : Continuous (FourierTransform.fourier (fun x ↦ (f x : ℂ)) : ℝ → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (show MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) from hf.ofReal)
  exact Complex.continuous_re.comp (h.comp (continuous_id.div_const (2 * Real.pi)))

private theorem crossing_zero {a : ℝ} {g : ℝ → ℝ} (ha : 0 < a) (hc : Continuous g)
    (h : ∀ t : ℝ, 0 ≤ -(t ^ 2 - a ^ 2) * g t) : g a = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (hc.continuousWithinAt (x := a) (s := Set.Ioi a)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : a ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht ha.le (by decide)
    exact
      le_of_not_gt fun hg ↦
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hp)) hg).not_ge (h t)
  apply ge_of_tendsto (hc.continuousWithinAt (x := a) (s := Set.Iio a)).tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with t ht ht0
  have hp : t ^ 2 < a ^ 2 := pow_lt_pow_left₀ ht (le_of_lt ht0) (by decide)
  exact nonneg_of_mul_nonneg_right (h t) (neg_pos.mpr (sub_neg.mpr hp))

/-- At a positive root of a nonnegative spectrum the first compact
solution has a zero cosine moment too. Its transform changes sign at
the root because the multiplier changes sign there. -/
theorem BandSource.next_zero {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : 0 < a)
    (hk : ∀ t, 0 ≤ (splineAngularFourier f t).re) (hz : bandMoment f Real.cos a R 0 = 0) :
    bandMoment (bandSolve f a R) Real.cos a R 0 = 0 := by
  have hu := h.solve ha.ne' hz
  have he := h.equation ha.ne' hz
  have hh : (splineAngularFourier (bandSolve f a R) a).re = 0 := by
    apply crossing_zero ha (angular_re_continuous hu.integrable)
    intro t
    have ht := hk t
    rw [he.transform h.integrable, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at ht
    rw [neg_mul]
    exact ht
  rw [hu.cosine] at hh
  linarith only [hh]

end PseudoPrime.PrimeTestBounds.MillerRabin
