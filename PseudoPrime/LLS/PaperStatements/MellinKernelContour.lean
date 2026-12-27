/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.InverseMellin
public import PseudoPrime.LLS.PaperStatements.MellinKernelBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PseudoPrime.AnalyticNumberTheory.Rectangles.Boundary
public import PseudoPrime.AnalyticNumberTheory.Rectangles.VerticalLimits
public import PseudoPrime.AnalyticNumberTheory.Rectangles.LocalResidueAssembly

/-! # Contour shift and two-sided bounds for Mellin kernels

Quadratic decay gives absolute convergence on strip lines avoiding the pole.
Holomorphic regularization computes the residue across `-1/2`; quadratic
horizontal decay gives the inverse-Mellin contour shift. The resulting
two-sided transform bound controls the smoothed Mangoldt summands.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

/-- On every strip line avoiding the possible pole, the kernel is absolutely
integrable. Holomorphy gives continuity; fixed distance from the pole and
quadratic decay give an inverse-square majorant. This supplies shifted lines. -/
theorem integrable_line_in_strip (K : MellinKernel) {c : ℝ} (hc : -1 / 2 - K.delta < c)
    (hc' : c ≤ 1 / 2 + K.delta) (hne : c ≠ -1 / 2) :
    MeasureTheory.Integrable (fun t : ℝ ↦ K.function ((c : ℂ) + Complex.I * t)) := by
  have hr (t : ℝ) : ((c : ℂ) + Complex.I * t).re = c := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hm (t : ℝ) : ((c : ℂ) + Complex.I * t).im = t := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add]
  have hs (t : ℝ) : (c : ℂ) + Complex.I * t ∈ K.region \ {(-1 / 2 : ℂ)} := by
    refine
      ⟨K.strip_subset
          (by
            rw [Set.mem_ofPred_eq, hr]; exact ⟨hc, hc'⟩),
        ?_⟩
    intro hz
    apply hne
    have he := congrArg Complex.re (Set.mem_singleton_iff.mp hz)
    simpa only [hr, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re] using he
  have hcont : Continuous (fun t : ℝ ↦ K.function ((c : ℂ) + Complex.I * t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht : ContinuousAt (fun y : ℝ ↦ (c : ℂ) + Complex.I * y) t :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    exact
      (K.holomorphic.differentiableAt
            ((K.region_open.sdiff isClosed_singleton).mem_nhds (hs t))).continuousAt.comp
        (f := fun y : ℝ ↦ (c : ℂ) + Complex.I * y) ht
  have hη : 0 < |c + 1 / 2| :=
    abs_pos.mpr
      (by
        intro he
        apply hne
        linarith only [he])
  obtain ⟨C, hC, hb⟩ := K.decay |c + 1 / 2| hη
  apply (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
  exact
    Filter.Eventually.of_forall
      (fun t ↦ by
        have hd : |c + 1 / 2| ≤ ‖(c : ℂ) + Complex.I * t + 1 / 2‖ := by
          have h := Complex.abs_re_le_norm ((c : ℂ) + Complex.I * t + 1 / 2)
          simpa only [Complex.add_re, hr, Complex.div_ofNat_re, Complex.one_re] using h
        have ht := Complex.abs_im_le_norm ((c : ℂ) + Complex.I * t)
        rw [hm] at ht
        have hsq := mul_self_le_mul_self (abs_nonneg t) ht
        rw [← pow_two, ← pow_two, sq_abs] at hsq
        have hn := hb _ (hs t).1 hd
        have hden : 1 + t ^ 2 ≤ 1 + ‖(c : ℂ) + Complex.I * t‖ ^ 2 := by nlinarith only [hsq]
        simpa only [div_eq_mul_inv] using
          hn.trans
            (div_le_div_of_nonneg_left hC.le (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))
              hden))

/-- For a positive argument, the inverse-Mellin integrand is absolutely
integrable on every strip line avoiding the pole. Its power factor has constant
norm on the line. This extends integrability to the left side of the pole. -/
theorem integrable_inverse_in_strip (K : MellinKernel) {c u : ℝ} (hc : -1 / 2 - K.delta < c)
    (hc' : c ≤ 1 / 2 + K.delta) (hne : c ≠ -1 / 2) (hu : 0 < u) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        K.function ((c : ℂ) + Complex.I * t) * (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) := by
  have hp : Continuous (fun t : ℝ ↦ (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  apply (integrable_line_in_strip K hc hc' hne).mul_bdd (c := u ^ (-c)) hp.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t ↦ (norm_mellin_power (t := t) hu).le)

end PseudoPrime.LLS.PaperStatements.MellinKernel
