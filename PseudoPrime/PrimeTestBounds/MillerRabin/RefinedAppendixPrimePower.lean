/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixFormula
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMellin
import PseudoPrime.AnalyticNumberTheory.RiemannXi.FinerLLSConstants2
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Real prime-power lower bound for the Appendix A test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Half the real multiplicity-weighted xi zero sum for the angular Fourier
transform of the reflected Appendix A zeta test. -/
noncomputable def refinedAppendixZetaZeroTerm (S : ℝ) : ℝ :=
  (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
        (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
          splineAngularFourier (refinedAppendixZetaTest S) (ρ : ℂ).im).re /
    2

/-- An inverse-square Fourier bound gives an absolutely convergent xi zero
sum under RH. The half-sum uses the certified xi mass bound 0.0231. -/
theorem abs_refined_zeta_zero_term_le (hRH : RiemannHypothesis) {S K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t : ℝ, ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ K / (1 / 4 + t ^ 2)) :
    |refinedAppendixZetaZeroTerm S| ≤ (231 / 10000) * K := by
  let X := AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity
  let f (ρ : AnalyticNumberTheory.RiemannXi.Zero) : ℂ :=
    (X (ρ : ℂ) : ℂ) * splineAngularFourier (refinedAppendixZetaTest S) (ρ : ℂ).im
  let w (ρ : AnalyticNumberTheory.RiemannXi.Zero) : ℝ := (X (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2
  have hnorm (ρ : AnalyticNumberTheory.RiemannXi.Zero) : ‖f ρ‖ ≤ K * w ρ := by
    have hr := AnalyticNumberTheory.RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property
    have hsq : ‖(ρ : ℂ)‖ ^ 2 = 1 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
      ring
    dsimp only [f, w]
    rw [norm_mul, Complex.norm_natCast, hsq]
    have hm := mul_le_mul_of_nonneg_left (hF (ρ : ℂ).im) (Nat.cast_nonneg (α := ℝ) (X ρ))
    refine hm.trans_eq ?_
    ring
  have hw : Summable w := AnalyticNumberTheory.RiemannXi.summable_inverse_square_mass_RH hRH
  have hnormSum : Summable (fun ρ ↦ ‖f ρ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm (hw.mul_left K)
  have hsum : ‖∑' ρ, f ρ‖ ≤ K * (2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass) := by
    refine (norm_tsum_le_tsum_norm hnormSum).trans ?_
    have hh := hnormSum.tsum_le_tsum hnorm (hw.mul_left K)
    rw [tsum_mul_left] at hh
    rw [show (∑' ρ, w ρ) = 2 * AnalyticNumberTheory.RiemannXi.riemannZeroMass from
        AnalyticNumberTheory.RiemannXi.tsum_zeroInvSq_eq_two_mass_RH hRH] at hh
    exact hh
  change |(∑' ρ, f ρ).re / 2| ≤ _
  rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
  have h := (Complex.abs_re_le_norm (∑' ρ, f ρ)).trans hsum
  have hm :=
    mul_le_mul_of_nonneg_left AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_231_div_10000 hK
  linarith only [h, hm]

/-- Under RH, the real half-sum in the zeta test agrees with the Fourier–Laplace zero sum. -/
theorem refined_zeta_zero_term_fourier_laplace (hRH : RiemannHypothesis) (S : ℝ) :
    refinedAppendixZetaZeroTerm S =
      (∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
            (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
              AnalyticNumberTheory.General.fourierLaplace
                (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
                (AnalyticNumberTheory.General.mellinFourierFrequency (ρ : ℂ))).re /
        2 := by
  unfold refinedAppendixZetaZeroTerm
  congr 2
  apply tsum_congr
  intro ρ
  rw [AnalyticNumberTheory.General.fourierLaplace_eq_weighted_fourier,
    AnalyticNumberTheory.General.mellinFourierFrequency_im,
    AnalyticNumberTheory.RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property,
    AnalyticNumberTheory.General.mellinFourierFrequency_re]
  simp only [sub_self, zero_div, mul_zero, zero_mul, Real.exp_zero, one_smul, splineAngularFourier]

/-- Only finitely many integers contribute to the arithmetic sum of the compact test. -/
theorem refined_zeta_arithmetic_summable (S : ℝ) :
    Summable
      (fun m : ℕ ↦
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest S (Real.log m)) := by
  let R := S + 13 / 2 - 155 / 10 ^ 8
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp R)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro m hm
  have hExp : Real.exp R < (m : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (Nat.le_of_not_gt (fun h ↦ hm (Finset.mem_range.mpr h))))
  have hLog : R < Real.log m := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos R) hExp
  have habs : R < |Real.log m| := hLog.trans_le (le_abs_self _)
  have hleft : S - |Real.log m| < 155 / 10 ^ 8 - 13 / 2 := by
    dsimp only [R] at habs
    linarith only [habs]
  have hneg := hleft.trans (by norm_num only : (155 / 10 ^ 8 - 13 / 2 : ℝ) < 0)
  rw [refinedAppendixZetaTest, refinedAppendixRemainder, refined_appendix_envelope_zero_left hleft,
    ite_eq_right hneg.not_ge, sub_zero, mul_zero]

/-- Pairing the two real von Mangoldt coefficients doubles the real prime-power sum. -/
theorem refined_zeta_complex_arithmetic_eq (S : ℝ) :
    splineZetaArithmetic (refinedAppendixZetaTest S) =
      ((2 *
            (∑' m : ℕ,
              (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
                refinedAppendixZetaTest S (Real.log m)) :
          ℝ) :
        ℂ) := by
  let f (m : ℕ) : ℝ :=
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * refinedAppendixZetaTest S (Real.log m)
  have hf : Summable f := refined_zeta_arithmetic_summable S
  have h0 : f 0 = 0 := by simp only [f, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  have hShift : ∑' m : ℕ, f (m + 1) = ∑' m : ℕ, f m := by
    have h := hf.tsum_eq_zero_add
    rw [h0, zero_add] at h
    exact h.symm
  unfold splineZetaArithmetic
  calc
    _ = ∑' n : ℕ, ((2 * f (n + 1) : ℝ) : ℂ) := by
      apply tsum_congr
      intro n
      dsimp only [f]
      push_cast
      ring
    _ = _ := by rw [← Complex.ofReal_tsum, tsum_mul_left, hShift]

/-- The real explicit formula for the continuous even Appendix A test. -/
def refinedAppendixZetaIdentity (S : ℝ) : Prop :=
  (∑' m : ℕ,
      (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * refinedAppendixZetaTest S (Real.log m)) =
    (AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re +
        refinedAppendixZetaGamma ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) S -
      refinedAppendixZetaZeroTerm S

/-- A complex formula with the evaluated real archimedean part gives the Appendix A identity. -/
theorem refined_zeta_identity_of_complex (hRH : RiemannHypothesis) {S : ℝ} {G : ℂ}
    (hGamma :
      G.re =
        2 * refinedAppendixZetaGamma ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) S)
    (hFormula :
      splineZetaArithmetic (refinedAppendixZetaTest S) =
        ((2 : ℝ) : ℂ) *
              AnalyticNumberTheory.General.fourierLaplace
                (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
                (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) +
            G -
          ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
            (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
              AnalyticNumberTheory.General.fourierLaplace
                (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
                (AnalyticNumberTheory.General.mellinFourierFrequency (ρ : ℂ))) :
    refinedAppendixZetaIdentity S := by
  rw [refined_zeta_complex_arithmetic_eq] at hFormula
  have hReal := congrArg Complex.re hFormula
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hReal
  unfold refinedAppendixZetaIdentity
  rw [refined_zeta_zero_term_fourier_laplace hRH S]
  linarith only [hReal, hGamma]

/-- The certified Fourier majorant and weighted size estimate turn the real
Appendix A explicit formula into its continuous prime-power lower bound. -/
theorem refined_zeta_prime_power_lower (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hS : 53 ≤ Real.log X)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hsize : ∀ u : ℝ, |refinedAppendixRemainder u| ≤ 150 * Real.exp (-u / 2))
    (hF :
      ∀ t : ℝ,
        ‖splineAngularFourier (refinedAppendixZetaTest (Real.log X)) t‖ ≤
          (3800 / 231) / (1 / 4 + t ^ 2)) :
    (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedAppendixZetaTest (Real.log X) (Real.log m) := by
  have hc := continuous_refined_appendix_zeta_test (Real.log X) hcontrols
  have hK : (0 : ℝ) ≤ 3800 / 231 := by norm_num only
  have hId :=
    refined_zeta_identity_of_complex hRH (refined_appendix_gamma_pair_re hc hK hF)
      (refined_appendix_complex_formula hRH hc hK hF)
  have hz := (le_abs_self _).trans (abs_refined_zeta_zero_term_le hRH hK hF)
  exact
    refined_appendix_zeta_lower_of_identity hX hS (hz.trans (by norm_num only)) hcontrols hsize hId

end PseudoPrime.PrimeTestBounds.MillerRabin
