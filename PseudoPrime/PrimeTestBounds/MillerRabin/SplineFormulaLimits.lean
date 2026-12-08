/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplinePairArithmetic
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplinePairArithmetic
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSmoothing
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorVerticalGrowth
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Arithmetic and Gamma limits for the smoothed spline tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The paired arithmetic sum of the zeta explicit formula for a real test. -/
noncomputable def splineZetaArithmetic (f : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ,
    (2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℂ)) * (f (Real.log (n + 1)) : ℂ) /
      (Real.sqrt (n + 1) : ℂ)

/-- Smoothing preserves convergence of the arithmetic term because a single
finite cutoff contains the logarithmic support of every test in the sequence. -/
theorem spline_zeta_arithmetic_tendsto {f : ℝ → ℝ} (hc : Continuous f) {R : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) :
    Filter.Tendsto (fun j : ℕ ↦ splineZetaArithmetic (splineSmooth f j)) Filter.atTop
      (nhds (splineZetaArithmetic f)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (R + 1))
  let term (g : ℝ → ℝ) (n : ℕ) : ℂ :=
    (2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℂ)) * (g (Real.log (n + 1)) : ℂ) /
      (Real.sqrt (n + 1) : ℂ)
  have hcut (n : ℕ) (hn : n ∉ Finset.range N) : R + 1 < |Real.log (n + 1)| := by
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by
      exact
        (Nat.cast_le.mpr (le_of_not_gt fun h ↦ hn (Finset.mem_range.mpr h))).trans
          (le_add_of_nonneg_right zero_le_one)
    have h := Real.log_lt_log (Real.exp_pos _) (hN.trans_le hle)
    rw [Real.log_exp] at h
    exact h.trans_le (le_abs_self _)
  have hEq (g : ℝ → ℝ) (hg : ∀ x, R + 1 < |x| → g x = 0) :
    splineZetaArithmetic g = ∑ n ∈ Finset.range N, term g n := by
    apply tsum_eq_sum
    intro n hn
    simp only [hg _ (hcut n hn), Complex.ofReal_zero, mul_zero, zero_div]
  rw [hEq f (fun x hx ↦ hR x (by linarith only [hx]))]
  have hh (j : ℕ) := hEq (splineSmooth f j) (fun _ hx ↦ spline_smooth_zero_outside hR j hx)
  simp only [hh]
  apply tendsto_finsetSum
  intro n _
  exact
    (tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (spline_smooth_tendsto hc (Real.log (n + 1))))).div_const
      _

/-- Smoothing preserves convergence of the arithmetic term because a single
finite cutoff contains the logarithmic support of every test in the sequence. -/
theorem spline_paired_arithmetic_tendsto (a : ℕ → ℂ) {f : ℝ → ℝ} (hc : Continuous f) {R : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) :
    Filter.Tendsto (fun j : ℕ ↦ splinePairedArithmetic a (splineSmooth f j)) Filter.atTop
      (nhds (splinePairedArithmetic a f)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (R + 1))
  let term (g : ℝ → ℝ) (n : ℕ) : ℂ :=
    (a (n + 1) + star (a (n + 1))) * (g (Real.log (n + 1)) : ℂ) / (Real.sqrt (n + 1) : ℂ)
  have hcut (n : ℕ) (hn : n ∉ Finset.range N) : R + 1 < |Real.log (n + 1)| := by
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by
      exact
        (Nat.cast_le.mpr (le_of_not_gt fun h ↦ hn (Finset.mem_range.mpr h))).trans
          (le_add_of_nonneg_right zero_le_one)
    have h := Real.log_lt_log (Real.exp_pos _) (hN.trans_le hle)
    rw [Real.log_exp] at h
    exact h.trans_le (le_abs_self _)
  have hEq (g : ℝ → ℝ) (hg : ∀ x, R + 1 < |x| → g x = 0) :
    splinePairedArithmetic a g = ∑ n ∈ Finset.range N, term g n := by
    apply tsum_eq_sum
    intro n hn
    simp only [hg _ (hcut n hn), Complex.ofReal_zero, mul_zero, zero_div]
  rw [hEq f (fun x hx ↦ hR x (by linarith only [hx]))]
  have hh (j : ℕ) := hEq (splineSmooth f j) (fun _ hx ↦ spline_smooth_zero_outside hR j hx)
  simp only [hh]
  apply tendsto_finsetSum
  intro n _
  exact
    (tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (spline_smooth_tendsto hc (Real.log (n + 1))))).div_const
      _

/-- Smoothing the logarithmic test also preserves the character-twisted arithmetic sum. -/
theorem spline_dirichlet_arithmetic_tendsto {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℝ → ℝ}
    (hc : Continuous f) {R : ℝ} (hR : ∀ x, R < |x| → f x = 0) :
    Filter.Tendsto
      (fun j : ℕ ↦
        splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ))
          (splineSmooth f j))
      Filter.atTop
      (nhds (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f)) :=
  spline_paired_arithmetic_tendsto _ hc hR

/-- The original critical-line Gamma integral converges along the smooth approximants. -/
theorem spline_gamma_integral_tendsto {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f)
    (hi : MeasureTheory.Integrable f) {R C K : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ t : ℝ,
          logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t) *
            mellin
              (AnalyticNumberTheory.General.logarithmicTestWeight
                (fun x ↦ (splineSmooth f n x : ℂ)))
              (((1 / 2 : ℝ) : ℂ) + Complex.I * t))
      Filter.atTop
      (nhds
        (∫ t : ℝ,
          logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t) *
            mellin (AnalyticNumberTheory.General.logarithmicTestWeight (fun x ↦ (f x : ℂ)))
              (((1 / 2 : ℝ) : ℂ) + Complex.I * t))) := by
  let s (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * t
  let G (t : ℝ) := logDeriv Complex.Gammaℝ (s t)
  have hs : Continuous s := by
    unfold s; fun_prop
  let χ : DirichletCharacter ℂ 1 := 1
  have hEq : χ.gammaFactor = Complex.Gammaℝ := by
    funext z
    simp only [χ, DirichletCharacter.gammaFactor, DirichletCharacter.even_one, ite_true]
  have hG :=
    AnalyticNumberTheory.DirichletLFunction.continuous_gammaLogDeriv_vertical χ (σ := 1 / 2)
      (by norm_num only)
  rw [hEq] at hG
  obtain ⟨A, hA, hB⟩ := gamma_half_weight_bound
  have hD := integrable_gamma_fourier_majorant.const_mul ((3 * A) * (8 * K))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence _ ?_ hD ?_ ?_
  · intro n
    let g (x : ℝ) : ℂ := splineSmooth f n x
    have hgc := (spline_smooth_contDiff hi n).continuous
    have hSupport : HasCompactSupport f :=
      HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc
        (fun x hx ↦ hR x (lt_of_not_ge fun h ↦ hx (abs_le.mp h)))
    have hgs : HasCompactSupport g :=
      (spline_smooth_compact hSupport n).comp_left Complex.ofReal_zero
    have hm :=
      (AnalyticNumberTheory.General.differentiable_mellin_logarithmicTestWeight g hgs
          (Complex.continuous_ofReal.comp hgc)).continuous
    exact (hG.mul (hm.comp hs)).aestronglyMeasurable
  · intro n
    exact
      Filter.Eventually.of_forall fun t ↦ by
        have hEven (x : ℝ) : (splineSmooth f n (-x) : ℂ) = splineSmooth f n x :=
          congrArg Complex.ofReal (spline_smooth_even he n x)
        rw [norm_mul,
          AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine _ hEven]
        have hb :=
          angular_fourier_convolution_norm_le (splineSmoothBump n).integrable_normed hi
            (splineSmoothBump n).nonneg_normed (splineSmoothBump n).integral_normed t
        have hFourier : ‖splineAngularFourier (splineSmooth f n) t‖ ≤ K / (1 / 4 + t ^ 2) :=
          hb.trans (hF t)
        calc
          _ ≤ ((3 * A) * Real.sqrt (1 + |t|)) * (K / (1 / 4 + t ^ 2)) :=
            mul_le_mul (hB t) hFourier (norm_nonneg _)
              (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          _ = (3 * A) * (Real.sqrt (1 + |t|) * (K / (1 / 4 + t ^ 2))) := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using
              (mul_le_mul_of_nonneg_left (gamma_fourier_majorize hK t)
                (show 0 ≤ 3 * A by positivity))
  · exact
      Filter.Eventually.of_forall fun t ↦
        tendsto_const_nhds.mul (spline_smooth_mellin_tendsto he hc hi hR hC (s t))

end PseudoPrime.PrimeTestBounds.MillerRabin
