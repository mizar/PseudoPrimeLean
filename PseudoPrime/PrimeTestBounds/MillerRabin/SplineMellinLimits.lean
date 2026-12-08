/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSmoothing
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSmoothing
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroDeriv
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Mellin and zero-sum limits of the smoothed spline tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Common compact support permits dominated convergence against any continuous weight. -/
theorem spline_smooth_weighted_integral_tendsto {f : ℝ → ℝ} (hf : Continuous f)
    (hi : MeasureTheory.Integrable f) {R C : ℝ} (hR : ∀ x, R < |x| → f x = 0) (hC : ∀ x, |f x| ≤ C)
    {w : ℝ → ℂ} (hw : Continuous w) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ x : ℝ, w x * (splineSmooth f n x : ℂ)) Filter.atTop
      (nhds (∫ x : ℝ, w x * (f x : ℂ))) := by
  let K := Set.Icc (-(R + 1)) (R + 1)
  let b := K.indicator (fun x ↦ C * ‖w x‖)
  have hK : IsCompact K := isCompact_Icc
  have hb : MeasureTheory.Integrable b := by
    exact
      ((continuous_const.mul hw.norm).continuousOn.integrableOn_compact hK).integrable_indicator
        hK.measurableSet
  refine MeasureTheory.tendsto_integral_of_dominated_convergence b ?_ hb ?_ ?_
  · intro n
    exact
      (hw.mul
          (Complex.continuous_ofReal.comp
            (spline_smooth_contDiff hi n).continuous)).aestronglyMeasurable
  · intro n
    exact
      Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K
        · rw [show b x = C * ‖w x‖ from Set.indicator_of_mem hx _, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_comm C]
          exact mul_le_mul_of_nonneg_left (spline_smooth_abs_le hC n x) (norm_nonneg _)
        · have hOut : R + 1 < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
          simp only [b, Set.indicator_of_notMem hx, spline_smooth_zero_outside hR n hOut,
            Complex.ofReal_zero, mul_zero, norm_zero, le_refl]
  · exact
      Filter.Eventually.of_forall fun x ↦
        tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (spline_smooth_tendsto hf x))

/-- The Mellin transforms of the even smooth approximants converge at every fixed complex point. -/
theorem spline_smooth_mellin_tendsto {f : ℝ → ℝ} (he : Function.Even f) (hf : Continuous f)
    (hi : MeasureTheory.Integrable f) {R C : ℝ} (hR : ∀ x, R < |x| → f x = 0) (hC : ∀ x, |f x| ≤ C)
    (s : ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        mellin
          (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (splineSmooth f n x : ℂ))) s)
      Filter.atTop
      (nhds
        (mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) s)) := by
  have hec (x : ℝ) : (f (-x) : ℂ) = f x := congrArg Complex.ofReal (he x)
  have hsc (n : ℕ) (x : ℝ) : (splineSmooth f n (-x) : ℂ) = splineSmooth f n x :=
    congrArg Complex.ofReal (spline_smooth_even he n x)
  simp only [AnalyticNumberTheory.General.mellin_logarithmicTestWeight
        (fun x ↦ (splineSmooth f _ x : ℂ)) (hsc _),
    AnalyticNumberTheory.General.mellin_logarithmicTestWeight (fun x ↦ (f x : ℂ)) hec,
    Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, Complex.real_smul, ← mul_assoc]
  apply spline_smooth_weighted_integral_tendsto hf hi hR hC
  fun_prop

/-- For any weighted critical-line zero family with summable inverse-square
mass, smoothing commutes with the full Mellin zero sum. This applies to
each primitive character separately as well as to their finite average. -/
theorem spline_weighted_critical_mellin_tendsto {ι : Type*} (γ w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable (fun j ↦ w j / (1 / 4 + (γ j) ^ 2))) {f : ℝ → ℝ} (he : Function.Even f)
    (hc : Continuous f) (hi : MeasureTheory.Integrable f) {R C K : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (hC : ∀ x, |f x| ≤ C) (hK : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∑' j,
          (w j : ℂ) *
            mellin
              (AnalyticNumberTheory.General.logarithmicTestWeight
                (fun x ↦ (splineSmooth f n x : ℂ)))
              (((1 / 2 : ℝ) : ℂ) + Complex.I * γ j))
      Filter.atTop
      (nhds
        (∑' j,
          (w j : ℂ) *
            mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ)))
              (((1 / 2 : ℝ) : ℂ) + Complex.I * γ j))) := by
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left K) ?_ ?_
  · intro j
    exact tendsto_const_nhds.mul (spline_smooth_mellin_tendsto he hc hi hR hC _)
  · exact
      Filter.Eventually.of_forall fun n j ↦ by
        have hEven (x : ℝ) : (splineSmooth f n (-x) : ℂ) = splineSmooth f n x :=
          congrArg Complex.ofReal (spline_smooth_even he n x)
        rw [AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine _ hEven,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
        change w j * ‖splineAngularFourier (splineSmooth f n) (γ j)‖ ≤ _
        have hb :=
          angular_fourier_convolution_norm_le (splineSmoothBump n).integrable_normed hi
            (splineSmoothBump n).nonneg_normed (splineSmoothBump n).integral_normed (γ j)
        exact (mul_le_mul_of_nonneg_left (hb.trans (hK (γ j))) (hw j)).trans_eq (by ring)

/-- The completed Dirichlet zero sum for a real Mellin test. -/
noncomputable def splineDirichletMellinZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : ℝ → ℝ) : ℂ :=
  ∑' ρ : AnalyticNumberTheory.DirichletLFunction.CompletedZero χ,
    (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℂ) *
      mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ

/-- For a primitive nonprincipal character, individual RH supplies a summable
majorant for passing the smoothing limit through its completed zero sum. -/
theorem spline_dirichlet_zero_tendsto {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hinv : χ⁻¹ ≠ 1) {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f)
    (hi : MeasureTheory.Integrable f) {R C K : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (hC : ∀ x, |f x| ≤ C) (hK : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    Filter.Tendsto (fun n : ℕ ↦ splineDirichletMellinZeros χ (splineSmooth f n)) Filter.atTop
      (nhds (splineDirichletMellinZeros χ f)) := by
  let Z := AnalyticNumberTheory.DirichletLFunction.CompletedZero χ
  let γ (ρ : Z) := (ρ : ℂ).im
  let w (ρ : Z) : ℝ := analyticOrderNatAt χ.completedLFunction (ρ : ℂ)
  have hr (ρ : Z) : (ρ : ℂ).re = 1 / 2 :=
    AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
  have hs : Summable (fun ρ : Z ↦ w ρ / (1 / 4 + (γ ρ) ^ 2)) := by
    refine
      (AnalyticNumberTheory.DirichletLFunction.summable_zero_invSquare_RH hq hRH hp hne hinv
            (show (1 : ℝ) ≤ 1 from le_rfl)).congr
        ?_
    intro ρ
    have hh : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 + (γ ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, γ]
      ring
    rw [hh]
  have hCoord (ρ : Z) : ((1 / 2 : ℝ) : ℂ) + Complex.I * γ ρ = (ρ : ℂ) := by
    apply Complex.ext
    · simp only [hr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    · simp only [γ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, Complex.ofReal_re]
  simpa only [hCoord, w, Complex.ofReal_natCast, splineDirichletMellinZeros] using
    spline_weighted_critical_mellin_tendsto γ w (fun _ ↦ Nat.cast_nonneg _) hs he hc hi hR hC hK

/-- The complex Mellin sum over xi zeros, with multiplicity. -/
noncomputable def splineZetaMellinZeros (f : ℝ → ℝ) : ℂ :=
  ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
    (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
      mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ))) ρ

/-- Under RH the inverse-square majorant is summable with multiplicity,
so the smoothed Mellin zero sums converge to the original zero sum. -/
theorem spline_zeta_zero_tendsto (hRH : RiemannHypothesis) {f : ℝ → ℝ} (he : Function.Even f)
    (hc : Continuous f) (hi : MeasureTheory.Integrable f) {R C K : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (hC : ∀ x, |f x| ≤ C) (hK : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    Filter.Tendsto (fun n : ℕ ↦ splineZetaMellinZeros (splineSmooth f n)) Filter.atTop
      (nhds (splineZetaMellinZeros f)) := by
  let X := AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity
  let w (ρ : AnalyticNumberTheory.RiemannXi.Zero) : ℝ := (X (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2
  have hw : Summable w := AnalyticNumberTheory.RiemannXi.summable_inverse_square_mass_RH hRH
  unfold splineZetaMellinZeros
  refine tendsto_tsum_of_dominated_convergence (hw.mul_left K) ?_ ?_
  · intro ρ
    exact tendsto_const_nhds.mul (spline_smooth_mellin_tendsto he hc hi hR hC (ρ : ℂ))
  · exact
      Filter.Eventually.of_forall fun n ρ ↦ by
        have hr :=
          AnalyticNumberTheory.RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property
        have hsq : ‖(ρ : ℂ)‖ ^ 2 = 1 / 4 + (ρ : ℂ).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
          ring
        have hρ : (ρ : ℂ) = ((1 / 2 : ℝ) : ℂ) + Complex.I * (ρ : ℂ).im := by
          apply Complex.ext
          · simp only [hr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
              Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
        have hEven (x : ℝ) : (splineSmooth f n (-x) : ℂ) = splineSmooth f n x :=
          congrArg Complex.ofReal (spline_smooth_even he n x)
        have hM :=
          AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine
            (fun x ↦ (splineSmooth f n x : ℂ)) hEven (ρ : ℂ).im
        rw [← hρ] at hM
        dsimp only [w]
        rw [norm_mul, Complex.norm_natCast, hsq, hM]
        change (X (ρ : ℂ) : ℝ) * ‖splineAngularFourier (splineSmooth f n) (ρ : ℂ).im‖ ≤ _
        have hb :=
          angular_fourier_convolution_norm_le (splineSmoothBump n).integrable_normed hi
            (splineSmoothBump n).nonneg_normed (splineSmoothBump n).integral_normed (ρ : ℂ).im
        have hm :=
          mul_le_mul_of_nonneg_left (hb.trans (hK (ρ : ℂ).im)) (Nat.cast_nonneg (α := ℝ) (X ρ))
        exact hm.trans_eq (by ring)

end PseudoPrime.PrimeTestBounds.MillerRabin
