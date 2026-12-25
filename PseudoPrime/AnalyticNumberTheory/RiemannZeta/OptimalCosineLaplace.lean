/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMellinComplement

/-! # Laplace integrals for the cosine complement -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For positive damping, taking real parts of the complex Laplace integral
gives the cosine contribution to the complement. -/
private theorem damped_cosine {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * Real.cos u) = s / (1 + s ^ 2) := by
  have hz : (-(s : ℂ) + Complex.I).re < 0 := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, add_zero] using
      neg_lt_zero.mpr hs
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re,
    Complex.exp_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, neg_zero, add_zero, zero_add,
    sub_zero, one_mul, zero_mul, zero_div, neg_mul_neg] at h
  rw [h, sq, add_comm (1 : ℝ)]

/-- Positive damping gives a strictly positive integral of the cosine complement.
Subtracting the real part from the exponential integral yields its rational form. -/
theorem damped_complement {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(s * u)) * (1 - Real.cos u)) = 1 / (s * (1 + s ^ 2)) := by
  have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hd := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg s)
  have hc : MeasureTheory.IntegrableOn (fun u ↦ Real.exp (-s * u) * Real.cos u) (Set.Ioi 0) := by
    by_contra hn
    exact (div_pos hs hd).ne' ((damped_cosine hs).symm.trans (MeasureTheory.integral_undef hn))
  simp only [← neg_mul, mul_sub, mul_one]
  rw [MeasureTheory.integral_sub he hc, integral_exp_mul_Ioi (neg_lt_zero.mpr hs), mul_zero,
    Real.exp_zero, neg_div_neg_eq, damped_cosine hs, div_sub_div _ _ hs.ne' hd.ne']
  ring

/-- For a nonnegative measurable kernel on two positive rays, positive row integrals
and a positive iterated integral imply integrability. This permits the Laplace swap. -/
theorem positive_ray_swap {f : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry f))
    (hn : ∀ x > 0, ∀ y > 0, 0 ≤ f x y) (hr : ∀ x > 0, 0 < ∫ y in Set.Ioi (0 : ℝ), f x y)
    (ht : 0 < ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), f x y) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), f x y) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), f x y := by
  have ha :=
    MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (measurableSet_Ioi (a := (0 : ℝ)))
  apply MeasureTheory.integral_integral_swap
  refine (MeasureTheory.integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact
      ha.mono fun x hx ↦
        Classical.byContradiction fun h ↦ (hr x hx).ne' (MeasureTheory.integral_undef h)
  · have hi :
      MeasureTheory.IntegrableOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), f x y) (Set.Ioi (0 : ℝ)) := by
      by_contra h
      exact ht.ne' (MeasureTheory.integral_undef h)
    apply MeasureTheory.Integrable.congr hi
    exact
      ha.mono fun x hx ↦
        MeasureTheory.integral_congr_ae
          (ha.mono fun y hy ↦ (Real.norm_of_nonneg (hn x hx y hy)).symm)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
