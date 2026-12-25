/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCountCost
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountIntegral

/-! # Finite Abel summation for the histogram transform -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A joint continuous family of sample functions has a continuous
mean. Each bin uses a compact parametric interval integral. -/
private theorem sample_param {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun t ↦ sampleMean (f t) := by
  unfold sampleMean
  apply Continuous.div_const
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  apply
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t u ↦
      f t (binPoint i u))
  exact hf.comp (continuous_fst.prodMk ((bin_point_cont i).comp continuous_snd))

/-- The explicit derivative is continuous even at zero, since all
four sample means depend continuously on frequency. -/
theorem kernel_deriv_cont : Continuous (deriv differenceKernel) := by
  have hc : Continuous (Function.uncurry (fun t x : ℝ ↦ Real.cos (t * x))) :=
    Real.continuous_cos.comp (continuous_fst.mul continuous_snd)
  have hs : Continuous (Function.uncurry (fun t x : ℝ ↦ Real.sin (t * x))) :=
    Real.continuous_sin.comp (continuous_fst.mul continuous_snd)
  rw [show deriv differenceKernel = _ from funext difference_kernel_deriv]
  exact
    continuous_const.mul
      (((sample_param hs).mul
            (sample_param (f := fun t x ↦ Real.cos (t * x) * x) (hc.mul continuous_snd))).sub
        ((sample_param hc).mul
          (sample_param (f := fun t x ↦ Real.sin (t * x) * x) (hs.mul continuous_snd))))

/-- The regularized quotient has a continuous derivative on the
positive half-line, which is sufficient for finite Abel summation. -/
theorem kernel_quotient_cont (c : ℝ) :
    ContinuousOn (deriv (fun x ↦ (differenceKernel x - c) / x)) (Set.Ioi 0) := by
  have h :=
    (kernel_deriv_cont.mul continuous_id').sub
      (difference_kernel_differentiable.continuous.sub continuous_const (g := fun _ ↦ c))
  apply
    ContinuousOn.congr
      (h.continuousOn.div (continuous_id'.pow 2).continuousOn
        (fun x hx ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne'))
  exact fun x hx ↦ (kernel_quotient_deriv c hx).deriv

/-- Two-sided smooth counting term without the constant. Its
derivative produces the logarithmic density in the main integral. -/
@[expose]
noncomputable def countSmooth (t : ℝ) : ℝ :=
  (1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1)

/-- The derivative of the smooth count is the logarithmic density.
Positivity of the height permits cancelling the factor t. -/
theorem count_smooth_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt countSmooth ((Real.log t - Real.log (2 * Real.pi)) / Real.pi) t := by
  have h := ((Real.hasDerivAt_log ht.ne').sub_const (Real.log (2 * Real.pi))).sub_const 1
  convert ((hasDerivAt_id' t).const_mul (1 / Real.pi)).mul h using 1
  · rfl
  · simp only [div_eq_mul_inv]
    linear_combination -Real.pi⁻¹ * mul_inv_cancel₀ ht.ne'

/-- Separate the zero count into its smooth part and remainder.
On a compact positive interval the smooth part is continuous, so both
weighted integrals exist whenever the derivative weight is continuous. -/
private theorem count_split_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc a b)) :
    (∫ t in a..b, countRemainder t * g t) =
      (∫ t in a..b, zeroCount t * g t) - ∫ t in a..b, countSmooth t * g t := by
  have hp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hs : ContinuousOn countSmooth (Set.uIcc a b) := fun x hx ↦
    (count_smooth_deriv (hp x hx)).continuousAt.continuousWithinAt
  have hm : ContinuousOn (fun x ↦ countSmooth x * g x) (Set.uIcc a b) := hs.mul hg
  rw [←
    intervalIntegral.integral_sub ((zeroCount_integrable ha.le hab).mul_continuousOn hg)
      hm.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [countRemainder, max_eq_left (hp x hx).le, countSmooth, sub_mul]

/-- Abel summation with an explicit smooth density and remainder.
Clipping heights below a to a retains all multiplicities, even at
endpoints. The count at b enters only through its discrepancy. -/
theorem count_abel_smooth {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Set.uIcc a b)) :
    (∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * f (max a |ρ.im|)) =
      countRemainder b * f b + countSmooth a * f a +
          (∫ t in a..b, (Real.log t - Real.log (2 * Real.pi)) / Real.pi * f t) -
        ∫ t in a..b, countRemainder t * g t := by
  have hp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hc : ContinuousOn (fun t ↦ (Real.log t - Real.log (2 * Real.pi)) / Real.pi) (Set.uIcc a b) :=
    ((continuous_id'.continuousOn.log (fun t ht ↦ (hp t ht).ne')).sub continuousOn_const).div_const
      _
  have hs :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t ht ↦ count_smooth_deriv (hp t ht))
      (fun t ht ↦
        hd t
          (by
            rw [← Set.uIcc_of_le hab]; exact ht))
      hc.intervalIntegrable hg.intervalIntegrable
  rw [count_split_integral ha hab hg, zeroCount_weighted_integral ha.le hab hd hg, hs,
    show countRemainder b = zeroCount b - countSmooth b by
      rw [countRemainder, max_eq_left (ha.le.trans hab), countSmooth],
    zeroCount_eq_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Scale a test function by H in height space so its integral
against the discrepancy is a frequency integral with prefactor H. -/
private theorem scaled_discrepancy (q : ℝ → ℝ) (a b : ℝ) {H : ℝ} (hh : 0 < H) :
    (∫ t in a..b, countRemainder t * (H * (deriv q (H * t) * H))) =
      H * ∫ u in H * a..H * b, countRemainder (u / H) * deriv q u := by
  let g := fun u ↦ countRemainder (u / H) * deriv q u
  have h (t : ℝ) : countRemainder t * (H * (deriv q (H * t) * H)) = H * (H * g (H * t)) := by
    unfold g
    rw [mul_div_cancel_left₀ _ hh.ne']
    ring
  simp only [h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g hh.ne', smul_eq_mul, mul_inv_cancel_left₀ hh.ne']
  rfl

/-- Finite Abel identity for the two kernel pieces c = 1 and c = 0.
The last integral uses exactly the coordinates of the count budget. -/
theorem kernel_abel {a b H : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < H) (c : ℝ) :
    let q := fun u ↦ (differenceKernel u - c) / u
    let f := fun t ↦ H * q (H * t)
    (∑ ρ ∈ zerosUpTo b, (riemannZetaZeroMultiplicity ρ : ℝ) * f (max a |ρ.im|)) =
      countRemainder b * f b + countSmooth a * f a +
          (∫ t in a..b, (Real.log t - Real.log (2 * Real.pi)) / Real.pi * f t) -
        H * ∫ u in H * a..H * b, countRemainder (u / H) * deriv q u := by
  intro q f
  rw [← scaled_discrepancy q a b hh]
  apply count_abel_smooth ha hab
  · intro t ht
    have hd : DifferentiableAt ℝ q (H * t) :=
      (kernel_quotient_deriv c (mul_pos hh (ha.trans_le ht.1))).differentiableAt
    have he := (hd.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul H)).const_mul H
    rw [mul_one] at he
    exact he
  · rw [Set.uIcc_of_le hab]
    have hc : Continuous fun t ↦ H * t := continuous_const.mul continuous_id'
    have hm : Set.MapsTo (fun t ↦ H * t) (Set.Icc a b) (Set.Ioi 0) := fun _ ht ↦
      mul_pos hh (ha.trans_le ht.1)
    exact
      continuousOn_const.mul
        (((kernel_quotient_cont c).comp hc.continuousOn hm).mul continuousOn_const)

/-- Restrict an absolutely integrable error to a finite interval
within its domain. Monotonicity of the absolute integral controls it. -/
private theorem interval_cost_le {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : Set.Ioc a b ⊆ s)
    {f : ℝ → ℝ} (hf : MeasureTheory.IntegrableOn f s) : |∫ t in a..b, f t| ≤ ∫ t in s, |f t| := by
  rw [intervalIntegral.integral_of_le hab]
  have h :=
    MeasureTheory.norm_integral_le_integral_norm (μ := MeasureTheory.volume.restrict (Set.Ioc a b))
      f
  simp only [Real.norm_eq_abs] at h
  exact
    h.trans
      (MeasureTheory.setIntegral_mono_set hf.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hs))

/-- The sum of the two finite Abel remainder terms is bounded
uniformly in the endpoints. The split is at unit frequency. -/
theorem kernel_abel_cost (hRH : RiemannHypothesis) {H a b : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 1 ≤ b) :
    |H * (∫ u in a..1, countRemainder (u / H) * deriv (fun y ↦ (differenceKernel y - 1) / y) u) +
          H *
            (∫ u in (1 : ℝ)..b,
              countRemainder (u / H) * deriv (fun y ↦ differenceKernel y / y) u)| ≤
      kernelCountCost H := by
  obtain ⟨⟨h, _⟩, ⟨k, _⟩⟩ := kernel_count_parts hRH hh
  rw [← mul_add, abs_mul, abs_of_pos hh.1]
  apply mul_le_mul_of_nonneg_left _ hh.1.le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact interval_cost_le ha.2 (Set.Ioc_subset_Ioc_left ha.1) h
  · exact interval_cost_le hb Set.Ioc_subset_Ioi_self k

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
