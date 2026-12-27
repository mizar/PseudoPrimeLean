/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.MellinKernelResidueSeries
public import PseudoPrime.LLS.PaperStatements.MellinKernelArithmeticMellin
public import PseudoPrime.LLS.PaperStatements.MellinKernelGammaBounds

/-!
# Exact explicit formula for general Mellin kernels

Separate the completed contour into the arithmetic logarithmic derivative and gamma factor.
The weighted Mangoldt series is expressed using the pole, zero series and vertical integrals.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

open AnalyticNumberTheory.DirichletL in
/-- For a nonprincipal character and a point with real part at least one, the weighted
negative ordinary logarithmic derivative equals its completed counterpart plus the
weighted gamma logarithmic derivative. All factors are nonzero in this half-plane.
This separates the arithmetic contour into completed and archimedean parts. -/
theorem arithmetic_logDeriv_eq_completed_add_gamma {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) (w : ℂ) :
    -logDeriv (DirichletCharacter.LFunction χ) s * w =
      -logDeriv χ.completedLFunction s * w + logDeriv (DirichletCharacter.gammaFactor χ) s * w := by
  have hp : 0 < s.re := zero_lt_one.trans_le hs
  rw [L_logDeriv_sub_gamma_of_regular hne (completed_ne_zero_of_one_le_re hne hs)
      (gammaFactor_ne_zero_of_re_pos χ hp) (analyticAt_gammaFactor_of_re_pos χ hp).differentiableAt]
  ring

/-- The real Mellin normalization, cast to the complex numbers, cancels the nonzero
factor `2π`. This converts completed contour integrals into normalized arithmetic sums. -/
theorem mellin_normalization_mul_two_pi :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi : ℂ) = 1 := by
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num only) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

open AnalyticNumberTheory.DirichletL in
/-- For primitive nonprincipal GRH data, scale at least one, and admissible lines enclosing
the shifted zeros and kernel pole, the smoothed Mangoldt series equals the pole residue
minus the oscillatory zero sum plus the normalized left completed integral and right gamma
integral. The Euler-series formula, completion factorization and infinite contour identity
prove this exact equality. Uniform estimates of its remaining integrals yield Lemma 6.1. -/
theorem tsum_summand_eq_completed_residue_formula (K : MellinKernel) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {a b x : ℝ} (hab : a < b)
    (ha : -1 / 2 - K.delta < a) (hb : b ≤ 1 / 2 + K.delta) (ha' : -3 / 2 ≤ a) (hb' : b ≤ 3 / 2)
    (hx : 1 ≤ x) (haleft : a < -1 / 2) (hbright : 1 / 2 < b) :
    let W := fun s : ℂ => K.function s * (x : ℂ) ^ s
    let F := fun s : ℂ => -logDeriv χ.completedLFunction (s + 1 / 2) * W s
    (∑' n : ℕ, K.summand χ x n) =
      weightedResidue K (fun z : ℂ => χ.completedLFunction (z + 1 / 2)) x (-1 / 2) -
          (∑' ρ : ℂ, K.oscillatingZeroTerm χ x ρ) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F ((a : ℂ) + Complex.I * t)) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t : ℝ,
            logDeriv (DirichletCharacter.gammaFactor χ) (((b : ℂ) + Complex.I * t) + 1 / 2) *
              W ((b : ℂ) + Complex.I * t)) := by
  let W := fun s : ℂ => K.function s * (x : ℂ) ^ s
  let F := fun s : ℂ => -logDeriv χ.completedLFunction (s + 1 / 2) * W s
  let G := fun t : ℝ =>
    logDeriv (DirichletCharacter.gammaFactor χ) (((b : ℂ) + Complex.I * t) + 1 / 2) *
      W ((b : ℂ) + Complex.I * t)
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hiF := integrable_completed_right_line K hne hbright hb hb' hxpos
  have hiG : MeasureTheory.Integrable G := by
    simpa only [G, W, mul_assoc] using
      integrable_gammaFactor_power_line K χ (by linarith only [hbright]) hb hb' hxpos
  have he :
    (∫ t : ℝ,
        -logDeriv (DirichletCharacter.LFunction χ) (((b : ℂ) + Complex.I * t) + 1 / 2) *
          W ((b : ℂ) + Complex.I * t)) =
      (∫ t : ℝ, F ((b : ℂ) + Complex.I * t)) + (∫ t : ℝ, G t) := by
    rw [←
      MeasureTheory.integral_add (f := fun t : ℝ => F ((b : ℂ) + Complex.I * t)) (g := G) (μ :=
        MeasureTheory.volume)
        (show MeasureTheory.Integrable (fun t : ℝ => F ((b : ℂ) + Complex.I * t)) from hiF) hiG]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    apply arithmetic_logDeriv_eq_completed_add_gamma hne
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.div_ofNat_re,
      Complex.one_re]
    linarith only [hbright]
  have hv :=
    completed_vertical_difference_eq_residues K hq hGRH hp hne hinv hab ha hb ha' hb' hx haleft
      hbright
  have hv' :
    (∫ t : ℝ, F ((b : ℂ) + Complex.I * t)) =
      (∫ t : ℝ, F ((a : ℂ) + Complex.I * t)) +
        (2 * Real.pi : ℂ) *
          (weightedResidue K (fun z : ℂ => χ.completedLFunction (z + 1 / 2)) x (-1 / 2) -
            ∑' ρ : ℂ, K.oscillatingZeroTerm χ x ρ) := by
    apply sub_eq_iff_eq_add'.mp
    simpa only [F, W, mul_comm] using hv
  dsimp only
  rw [tsum_summand_eq_integral_logDeriv K χ hxpos hbright hb, he, hv', mul_add, mul_add, ←
    mul_assoc, mellin_normalization_mul_two_pi, one_mul]
  ring

end PseudoPrime.LLS.PaperStatements.MellinKernel
