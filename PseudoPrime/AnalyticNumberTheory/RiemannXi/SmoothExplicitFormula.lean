/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
public import PseudoPrime.AnalyticNumberTheory.General.MellinCompletionZeroIdentity
public import PseudoPrime.AnalyticNumberTheory.General.MellinEndpointIntegrals
import all PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
import PseudoPrime.AnalyticNumberTheory.RiemannXi.Conjugation
import PseudoPrime.AnalyticNumberTheory.RiemannXi.VerticalLogDerivGrowth
import PseudoPrime.AnalyticNumberTheory.General.MellinZeroIntegral
import PseudoPrime.AnalyticNumberTheory.General.CompletedProductBounds
import PseudoPrime.AnalyticNumberTheory.General.ArchimedeanGammaGrowth

/-! # Zeta explicit formula for smooth even tests -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- On the right half-plane the completed zeta factorization is pointwise valid. -/
theorem xi_right_completion {s : ℂ} (hs : 1 < s.re) :
    (-2 : ℂ) * riemannXi s =
      s * (1 - s) *
        (General.archimedeanGammaFactor (fun _ : Fin 1 ↦ (0 : ℂ)) s * riemannZeta s) := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num only at hs
  have h1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    exact (lt_irrefl _ hs)
  have hΓ : Complex.Gammaℝ s ≠ 0 := by
    intro h
    have hz := riemannZeta_def_of_ne_zero h0
    rw [h, div_zero] at hz
    exact riemannZeta_ne_zero_of_one_lt_re hs hz
  rw [zeta_archimedean_factor, riemannZeta_def_of_ne_zero h0]
  rw [completedRiemannZeta_eq, riemannXi]
  rw [mul_div_cancel₀ _ hΓ, mul_sub (s * (1 - s)), mul_sub (s * (1 - s)),
    mul_assoc s (1 - s) (1 / (1 - s)), mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h1)),
    mul_comm s (1 - s), mul_assoc (1 - s) s (1 / s), mul_div_cancel₀ _ h0]
  ring

/-- The von Mangoldt Dirichlet series is minus the logarithmic derivative on the right. -/
theorem zeta_logDeriv_right {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = -LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  simp only [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv,
    Pi.div_apply, neg_div, neg_neg]

/-- On the right half-plane the completed logarithmic derivative separates
into the two endpoint terms, the Gamma factor, and the arithmetic series. -/
theorem xi_right_logDeriv {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun z ↦ (-2 : ℂ) * riemannXi z) s =
      (1 / s + 1 / (s - 1)) + logDeriv Complex.Gammaℝ s -
        LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  let G := General.archimedeanGammaFactor (fun _ : Fin 1 ↦ (0 : ℂ))
  let Q (z : ℂ) := (z * (1 - z)) ^ (1 : ℤ) * ((1 : ℂ) ^ (z / 2) * G z * riemannZeta z)
  have hEq : (fun z ↦ (-2 : ℂ) * riemannXi z) =ᶠ[nhds s] Q := by
    have hRight : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hRight] with z hz
    simpa only [Q, G, zpow_one, Complex.one_cpow, one_mul] using xi_right_completion hz
  have h0 : s ≠ 0 := ne_of_apply_ne Complex.re (ne_of_gt (zero_lt_one.trans hs))
  have h1 : s ≠ 1 := ne_of_apply_ne Complex.re (ne_of_gt hs)
  have hκ : ∀ _j : Fin 1, (-1 : ℝ) < (0 : ℂ).re := by
    intro _
    norm_num only [Complex.zero_re, neg_lt_self_iff, zero_lt_one]
  have hG : G s ≠ 0 := General.archimedeanGammaFactor_ne_zero hs hκ
  have hdG : DifferentiableAt ℂ G s := General.differentiableAt_archimedeanGammaFactor hs hκ
  have hLog : logDeriv (fun z ↦ (-2 : ℂ) * riemannXi z) s = logDeriv Q s := by
    simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
  have hGamma : G = Complex.Gammaℝ := funext zeta_archimedean_factor
  rw [hLog,
    General.logDeriv_regularizedCompletion (q := (1 : ℂ)) one_ne_zero 1 (F := Q) (G := G) (L :=
      riemannZeta) (fun _ _ _ ↦ rfl) h0 h1 hG (riemannZeta_ne_zero_of_one_lt_re hs) hdG
      (differentiableAt_riemannZeta h1),
    hGamma, zeta_logDeriv_right hs]
  simp only [Int.cast_one, one_mul, Complex.log_one, zero_div, add_zero, sub_eq_add_neg]

/-- The right contour integrand after completing the von Mangoldt series. -/
noncomputable def zetaRightContour (s : ℂ) : ℂ :=
  (1 / s + 1 / (s - 1)) + logDeriv Complex.Gammaℝ s -
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s

/-- The right integrand equals the logarithmic derivative of xi. -/
theorem xi_logDeriv_eq_right_contour {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannXi s = zetaRightContour s := by
  have h := xi_right_logDeriv hs
  rw [logDeriv_const_mul s (-2 : ℂ) (by norm_num only)] at h
  exact h

private theorem xi_conjugate_fe (s : ℂ) :
    riemannXi s = (1 : ℂ) * star (riemannXi (1 - star s)) := by
  simp only [one_mul, riemannXi_one_sub, Complex.star_def, riemannXi_conj, starRingEnd_self_apply]

/-- Both xi contour integrals reduce to the same explicit right integrand.
The left line uses evenness of the Mellin test and conjugate reflection. -/
theorem xi_contour_vertical_difference (g : ℝ → ℂ) (he : Function.Even g) :
    (∫ t : ℝ,
          logDeriv riemannXi (((2 : ℝ) : ℂ) + t * Complex.I) *
            mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) -
        (∫ t : ℝ,
          logDeriv riemannXi (((-1 : ℝ) : ℂ) + t * Complex.I) *
            mellin (General.logarithmicTestWeight g) (((-1 : ℝ) : ℂ) + t * Complex.I)) =
      (∫ t : ℝ,
          zetaRightContour (((2 : ℝ) : ℂ) + t * Complex.I) *
            mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) +
        (∫ t : ℝ,
          star (zetaRightContour (((2 : ℝ) : ℂ) + (-t) * Complex.I)) *
            mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) := by
  rw [General.left_vertical_integral_eq_neg_reflected one_ne_zero xi_conjugate_fe
      differentiable_riemannXi g he,
    sub_neg_eq_add]
  have hr (t : ℝ) : 1 < (((2 : ℝ) : ℂ) + t * Complex.I).re := by
    norm_num only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_lt_two]
  congr 1
  · exact
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ by simp only [xi_logDeriv_eq_right_contour (hr t)])
  · exact
      MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ by
          have h := xi_logDeriv_eq_right_contour (hr (-t))
          simp only [Complex.ofReal_neg] at h
          simp only [h])

/-- Xi has at most linear logarithmic-derivative growth on the reference line. -/
theorem xi_reference_logDeriv_bound :
    ∃ A : ℝ,
      0 < A ∧ ∀ t : ℝ, ‖logDeriv riemannXi (((3 : ℝ) : ℂ) + t * Complex.I)‖ ≤ A * (1 + |t|) := by
  let κ (_ : Fin 1) : ℂ := 0
  have hκ : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  obtain ⟨B, hB, hΓ⟩ := General.exists_gammaFactor_linear_strip κ hκ 3 3 (by norm_num only) le_rfl
  let M := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 : ℝ)
  have hM : 0 ≤ M :=
    tsum_nonneg fun n ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨B + M + 2, by linarith only [hB, hM], fun t ↦ ?_⟩
  let s := ((3 : ℝ) : ℂ) + t * Complex.I
  have hs : s.re = 3 := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hsr : 2 ≤ s.re := by
    rw [hs]; norm_num only
  have hs1 : 1 < s.re := by
    rw [hs]; norm_num only
  have hE : ‖1 / s + 1 / (s - 1)‖ ≤ 2 := by
    simpa only [Int.cast_one, one_mul, Int.cast_ofNat, abs_one, mul_one] using
      General.norm_endpointLogDeriv_le 1 hsr
  have hG := hΓ 3 ⟨le_rfl, le_rfl⟩ t
  have hΓeq : General.archimedeanGammaFactor κ = Complex.Gammaℝ := funext zeta_archimedean_factor
  rw [hΓeq] at hG
  have hZ : ‖logDeriv riemannZeta s‖ ≤ M := by
    have hb :=
      DirichletL.norm_logDeriv_L_le_mangoldt_tsum (1 : DirichletCharacter ℂ 1)
        (show (1 : ℝ) < 3 by norm_num only) t
    simpa only [s, M, DirichletCharacter.LFunction_modOne_eq, neg_div, norm_neg, logDeriv_apply,
      mul_comm] using hb
  have heq := xi_logDeriv_eq_right_contour hs1
  rw [zetaRightContour, ← neg_neg (LSeries _ s), ← zeta_logDeriv_right hs1, sub_neg_eq_add] at heq
  change ‖logDeriv riemannXi s‖ ≤ _
  rw [heq]
  have hA := norm_add_le (1 / s + 1 / (s - 1)) (logDeriv Complex.Gammaℝ s)
  have hC := norm_add_le (1 / s + 1 / (s - 1) + logDeriv Complex.Gammaℝ s) (logDeriv riemannZeta s)
  change ‖logDeriv Complex.Gammaℝ s‖ ≤ _ at hG
  nlinarith only [hA, hC, hE, hG, hZ, mul_nonneg hM (abs_nonneg t), abs_nonneg t]

/-- The weighted xi zero sum for an even smooth compact test is the
sum of the right and reflected right contour integrals divided by 2π. -/
theorem xi_smooth_zero_contour (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (∑' ρ : ℂ, (analyticOrderNatAt riemannXi ρ : ℂ) * mellin (General.logarithmicTestWeight g) ρ) =
      ((∫ t : ℝ,
            zetaRightContour (((2 : ℝ) : ℂ) + t * Complex.I) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) +
          (∫ t : ℝ,
            star (zetaRightContour (((2 : ℝ) : ℂ) + (-t) * Complex.I)) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I))) /
        (2 * Real.pi : ℂ) := by
  have hright (s : ℂ) (hs : 1 < s.re) := riemannXi_ne_zero_of_one_lt_re hs
  have h0 : riemannXi 0 ≠ 0 := by
    rw [riemannXi_zero]; norm_num only
  obtain ⟨A, hA, href⟩ := xi_reference_logDeriv_bound
  have hV :=
    General.vertical_logDeriv_linear_bound one_ne_zero xi_conjugate_fe hright
      differentiable_riemannXi h0 hasOrderAtMostOne_riemannXi href
  have h2 (t : ℝ) : riemannXi (((2 : ℝ) : ℂ) + t * Complex.I) ≠ 0 := by
    apply riemannXi_ne_zero_of_one_lt_re
    norm_num only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_lt_two]
  have hneg (t : ℝ) : riemannXi (((-1 : ℝ) : ℂ) + t * Complex.I) ≠ 0 := by
    apply riemannXi_ne_zero_of_re_neg
    norm_num only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h26 : 0 ≤ 26 * A := mul_nonneg (by norm_num only) hA.le
  have hr :=
    General.integrable_vertical_logDeriv_mellin differentiable_riemannXi 2 (26 * A) h26 h2
      (fun t ↦ (hV t).1) g he hc hg
  have hl :=
    General.integrable_vertical_logDeriv_mellin differentiable_riemannXi (-1) (26 * A) h26 hneg
      (fun t ↦ (hV t).2) g he hc hg
  obtain ⟨C, hC, hb⟩ :=
    General.exists_height_with_quadratic_bound one_ne_zero xi_conjugate_fe hright
      differentiable_riemannXi h0 hasOrderAtMostOne_riemannXi hA href
  obtain ⟨U, B, hu, hb', ht⟩ :=
    General.exists_goodHeight_mellin_vertical_difference differentiable_riemannXi h0
      hasOrderAtMostOne_riemannXi one_ne_zero xi_conjugate_fe hright hC hb g he hc hg
  have hi :=
    (MeasureTheory.intervalIntegral_tendsto_integral hr hb' hu).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hl hb' hu)
  have hlim := tendsto_nhds_unique ht hi
  rw [xi_contour_vertical_difference g he] at hlim
  have hden : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num only) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply (eq_div_iff hden).mpr
  exact (mul_comm _ _).trans hlim

/-- Pair the right and reflected arithmetic integrals using evenness. -/
theorem zeta_mellin_arithmetic_pair (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (∑' n : ℕ,
        (2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℂ)) * g (Real.log (n + 1)) /
          (Real.sqrt (n + 1) : ℂ)) =
      -(1 / (2 * Real.pi) : ℝ) •
        ((∫ t : ℝ,
            logDeriv riemannZeta (((2 : ℝ) : ℂ) + t * Complex.I) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) +
          (∫ t : ℝ,
            star (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (-t) * Complex.I)) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I))) := by
  let a (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n
  have h0 : a 0 = 0 := by simp only [a, ArithmeticFunction.map_zero, Complex.ofReal_zero]
  have hs : LSeriesSummable a ((2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by norm_num only [Complex.ofReal_re, one_lt_two])
  have hlog (t : ℝ) :
    logDeriv riemannZeta (((2 : ℝ) : ℂ) + t * Complex.I) =
      -LSeries a (((2 : ℝ) : ℂ) + t * Complex.I) :=
    zeta_logDeriv_right
      (by
        norm_num only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_lt_two])
  simpa only [a, Complex.star_def, Complex.conj_ofReal, two_mul] using
    General.paired_sqrt_sum_eq_neg_logDeriv_integrals riemannZeta a h0 g he hc hg 2 hs hlog

/-- The two rational endpoint factors contribute twice the Mellin value at one. -/
theorem zeta_mellin_endpoint_pair (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (1 / (2 * Real.pi) : ℝ) •
        ((∫ t : ℝ,
            (1 / (((2 : ℝ) : ℂ) + t * Complex.I) + 1 / (((2 : ℝ) : ℂ) + t * Complex.I - 1)) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) +
          (∫ t : ℝ,
            star
                (1 / (((2 : ℝ) : ℂ) + (-t) * Complex.I) +
                  1 / (((2 : ℝ) : ℂ) + (-t) * Complex.I - 1)) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I))) =
      2 * mellin (General.logarithmicTestWeight g) 1 := by
  have h (t : ℝ) := General.star_reflected_endpoint_kernel 1 2 t
  simp only [Int.cast_one, one_mul] at h
  simp only [h, smul_add]
  have hE := General.normalized_integral_regularization_endpoint 1 g he hc hg 2 (by norm_num only)
  simp only [Int.cast_one, one_mul] at hE
  rw [hE, two_mul]

/-- The zeta explicit formula for even smooth compact Mellin tests. -/
theorem zeta_smooth_explicit_formula (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (∑' ρ : ℂ, (analyticOrderNatAt riemannXi ρ : ℂ) * mellin (General.logarithmicTestWeight g) ρ) +
        (∑' n : ℕ,
          (2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℂ)) * g (Real.log (n + 1)) /
            (Real.sqrt (n + 1) : ℂ)) =
      2 * mellin (General.logarithmicTestWeight g) 1 +
        (1 / (2 * Real.pi) : ℝ) • zetaGammaPair g (1 / 2) := by
  rw [xi_smooth_zero_contour g he hc hg, zeta_mellin_arithmetic_pair g he hc hg, ←
    zeta_gamma_pair_critical g he hc hg]
  simp only [zetaGammaPair, ← Complex.ofReal_neg]
  let s (t : ℝ) : ℂ := ((2 : ℝ) : ℂ) + t * Complex.I
  let W (t : ℝ) := mellin (General.logarithmicTestWeight g) (s t)
  let E (t : ℝ) := 1 / s t + 1 / (s t - 1)
  let G (t : ℝ) := logDeriv Complex.Gammaℝ (s t)
  let L (t : ℝ) := logDeriv riemannZeta (s t)
  have hE : MeasureTheory.Integrable (fun t ↦ E t * W t) := by
    simpa only [E, W, s, Int.cast_one, one_mul] using
      General.integrable_regularization_endpoint_mellin 1 g he hc hg 2 (by norm_num only)
  let κ (_ : Fin 1) : ℂ := 0
  have hk : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  have hΓ : General.archimedeanGammaFactor κ = Complex.Gammaℝ := funext zeta_archimedean_factor
  have hgI :=
    General.integrable_archimedeanGamma_mellin_of_nonneg κ hk 2 (by norm_num only) g he hc hg
  rw [hΓ] at hgI
  have hG : MeasureTheory.Integrable (fun t ↦ G t * W t) := hgI
  have hEd (t : ℝ) : star (E (-t)) = E t := by
    simpa only [E, s, Int.cast_one, one_mul, Complex.ofReal_neg] using
      General.star_reflected_endpoint_kernel 1 2 t
  have hGd (t : ℝ) : star (G (-t)) = G t := by
    have h := General.star_reflected_archimedeanGamma_logDeriv κ hk 2 t (by norm_num only)
    have hκ : (fun j ↦ star (κ j)) = κ := by
      funext j; simp only [κ, star_zero]
    rw [hκ, hΓ] at h
    simpa only [G, s, Complex.ofReal_neg] using h
  let a (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n
  have hs : LSeriesSummable a ((2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by norm_num only [Complex.ofReal_re, one_lt_two])
  have hlog (t : ℝ) : L t = -LSeries a (s t) :=
    zeta_logDeriv_right
      (by
        norm_num only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_lt_two])
  obtain ⟨hL, hLd⟩ :=
    General.integrable_paired_logDeriv_mellin_of_LSeries riemannZeta a 2
      (mellin (General.logarithmicTestWeight g)) hs
      (General.verticalIntegrable_mellin_logarithmicTestWeight g he hc hg 2) hlog
  have hR (t : ℝ) : zetaRightContour (s t) = E t + G t + L t := by
    simp only [zetaRightContour, E, G, hlog, a, sub_eq_add_neg]
  have hEp := zeta_mellin_endpoint_pair g he hc hg
  simp only [← Complex.ofReal_neg] at hEp
  change
    (1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, E t * W t) + (∫ t : ℝ, star (E (-t)) * W t)) = _ at hEp
  simp only [hEd] at hEp
  change
    ((∫ t : ℝ, zetaRightContour (s t) * W t) + (∫ t : ℝ, star (zetaRightContour (s (-t))) * W t)) /
          (2 * Real.pi : ℂ) +
        -(1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, L t * W t) + (∫ t : ℝ, star (L (-t)) * W t)) =
      2 * mellin (General.logarithmicTestWeight g) 1 +
        (1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, G t * W t) + (∫ t : ℝ, star (G (-t)) * W t))
  have hiL : MeasureTheory.Integrable (fun t ↦ L t * W t) := hL
  have hiLd : MeasureTheory.Integrable (fun t ↦ star (L (-t)) * W t) := by
    simpa only [s, L, W, Complex.ofReal_neg] using hLd
  have split (P : ℝ → ℂ) (hP : MeasureTheory.Integrable P) :
    (∫ t : ℝ, E t * W t + G t * W t + P t) =
      (∫ t : ℝ, E t * W t) + (∫ t : ℝ, G t * W t) + ∫ t : ℝ, P t := by
    exact
      (MeasureTheory.integral_add (hE.add hG) hP).trans
        (congrArg (· + ∫ t : ℝ, P t) (MeasureTheory.integral_add hE hG))
  simp only [hR, star_add, hEd, hGd, add_mul]
  rw [split _ hiL, split _ hiLd]
  rw [← hEp]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannXi
