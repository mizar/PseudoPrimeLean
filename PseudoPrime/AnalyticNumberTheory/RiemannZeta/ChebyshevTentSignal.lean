/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTentTolerance
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTentConstants
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One real integral for psi at a prescribed accuracy -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The normalized integral at logarithmic input L. The supplied
real function J of height approximates the Poisson mass at 1/L.
The two sample rules below fix all choices, including h. -/
noncomputable def psiTentSignal (L : ℝ) (J : ℝ → ℝ) : ℝ :=
  psiSampleIntegral (1 / L) L (tentStep L) J / Real.exp (L / 2)

/-- A real signal evaluated from two xi norms per height.
The symmetric logarithmic difference uses squared displacements
(1 ± 1/(4L³))/L². Neither zero data nor a derivative of xi occurs. -/
noncomputable def psiSecantSignal (L : ℝ) : ℝ :=
  psiTentSignal L (RiemannXi.xiSecant (1 / L) (tentRadius L))

/-- An alternative real signal with a deterministic number of
angles per height, one more than the count for tentHeight L.
Each sample of its angular deficit lies in [0,2] under RH. -/
noncomputable def psiAngleSignal (L : ℝ) : ℝ :=
  psiTentSignal L (RiemannXi.xiSample (1 / L) (RiemannXi.angleCount (tentHeight L) + 1))

/-- The exact arithmetic smoothing loss at L ≥ 60 is at most
exp(L/2)/(16L³) for the undisturbed mass integral. Substitute
x = exp L in the estimate for a real tent shift. -/
private theorem mass_error_exp (hRH : RiemannHypothesis) {L : ℝ} (hL : 60 ≤ L) :
    |psiMassIntegral (1 / L) L (tentStep L) - (Chebyshev.psi (Real.exp L) - Real.exp L)| ≤
      Real.exp (L / 2) / (16 * L ^ 3) := by
  obtain ⟨ha, hb⟩ := tent_displacement hL
  obtain ⟨hp, hu⟩ := tentStep_bounds hL
  have hx := Real.one_le_exp (show 0 ≤ L from by linarith only [hL])
  have he := psiMassIntegral_error hRH ha hb hx hp (by linarith only [hu])
  rw [Real.log_exp] at he
  exact he.trans (tent_arithmetic_le hL)

/-- With the chosen tolerance and at logarithmic input at least
60, the amplitude and three kernel ranges cost at most exp(L/2)
divided by 8L³. First bound the amplitude by exp(L/2)/2, then
cancel two powers of L against the tolerance. -/
private theorem sampling_constant {L : ℝ} (hL : 60 ≤ L) :
    4 * Analysis.tentAmplitude (1 / 2 + 1 / L) (tentStep L) L / (1 / L) *
        (tentTolerance L * (3 + Real.log (tentCutoff L))) ≤
      Real.exp (L / 2) / (8 * L ^ 3) := by
  have hp : 0 < L := by linarith only [hL]
  have ha := (tent_displacement hL).1
  have ht := (tentTolerance_pos hL).le
  have hc := mul_le_mul_of_nonneg_left (tent_amplitude_le hL) (by norm_num only : (0 : ℝ) ≤ 4)
  have he := div_le_div_of_nonneg_right hc ha.le
  have hn :=
    div_nonneg
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4)
        (Analysis.tentAmplitude_nonneg (1 / 2 + 1 / L) (tentStep L) L))
      ha.le
  refine
    (mul_le_mul_of_nonneg he (mul_le_mul_of_nonneg_left (tentCutoff_log hL).1 ht) hn
          (mul_nonneg ht hp.le)).trans_eq
      ?_
  rw [div_div_eq_mul_div, div_one, tentTolerance, div_mul_eq_mul_div, ←
    mul_div_assoc _ (1 * L) (16 * L ^ 5),
    div_eq_div_iff (mul_pos (by norm_num only) (pow_pos hp 5)).ne'
      (mul_pos (by norm_num only) (pow_pos hp 3)).ne']
  ring

/-- Combine the arithmetic and integral losses. The denominators
are chosen so that their sum is exactly 3/(16L³) after dividing
by the positive square root. -/
private theorem signal_losses {L A B C : ℝ} (ha : |A - B| ≤ Real.exp (L / 2) / (8 * L ^ 3))
    (hb : |B - C| ≤ Real.exp (L / 2) / (16 * L ^ 3)) :
    |C / Real.exp (L / 2) - A / Real.exp (L / 2)| ≤ 3 / (16 * L ^ 3) := by
  have he := (abs_sub_le A B C).trans (add_le_add ha hb)
  rw [← sub_div, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), abs_sub_comm]
  exact he.trans_eq (by ring)

/-- Under RH at L ≥ 60, any measurable signal J within the mass
itself everywhere and within the prescribed tolerance through the
logarithmic height recovers the signed normalized error within
3/(16L³). Apply the analytic tail bound without discarding the
outer range. The next two theorems supply both bounds on J. -/
theorem psiTentSignal_error (hRH : RiemannHypothesis) {L : ℝ} (hL : 60 ≤ L) {J : ℝ → ℝ}
    (hc : MeasureTheory.AEStronglyMeasurable J)
    (hm : ∀ t, |RiemannXi.poissonMass (1 / L) t - J t| ≤ RiemannXi.poissonMass (1 / L) t)
    (he :
      ∀ t,
        Real.log (|t| + 2) ≤ tentHeight L →
          |RiemannXi.poissonMass (1 / L) t - J t| ≤ tentTolerance L) :
    |(Chebyshev.psi (Real.exp L) - Real.exp L) / Real.exp (L / 2) - psiTentSignal L J| ≤
      3 / (16 * L ^ 3) := by
  obtain ⟨ha, hb⟩ := tent_displacement hL
  obtain ⟨hu, hw⟩ := tentCutoff_bounds hL
  have hs :=
    psiSample_error_log hRH ha hb (show 0 ≤ L from by linarith only [hL]) (tentStep_bounds hL).1 hu
      hw.ge (tentHeight_bounds hL).1 (tentCutoff_log hL).2 (tentTolerance_pos hL).le
      (tent_tail_le hL) hc hm he
  exact signal_losses (hs.trans (sampling_constant hL)) (mass_error_exp hRH hL)

/-- At every L ≥ 60 under RH the real integral from two xi norms
recovers (psi(exp L)-exp L)/exp(L/2) to absolute error 3/(16L³).
Use the symmetric difference and its uniform relative error. -/
theorem psiSecantSignal_error (hRH : RiemannHypothesis) {L : ℝ} (hL : 60 ≤ L) :
    |(Chebyshev.psi (Real.exp L) - Real.exp L) / Real.exp (L / 2) - psiSecantSignal L| ≤
      3 / (16 * L ^ 3) := by
  obtain ⟨hr, hu⟩ := tentRadius_mem hL
  have hc := RiemannXi.continuous_xiSecant hRH (tent_displacement hL).1 hr hu
  exact
    psiTentSignal_error hRH hL hc.aestronglyMeasurable (tent_secant_global hRH hL)
      (fun _ ht => tent_secant_le hRH hL ht)

/-- Under RH at every L ≥ 60 the integral with the specified
angular sample count recovers the same signed normalized error
to within 3/(16L³). The angular estimate uses no height exceptions
or unproved moment bound. -/
theorem psiAngleSignal_error (hRH : RiemannHypothesis) {L : ℝ} (hL : 60 ≤ L) :
    |(Chebyshev.psi (Real.exp L) - Real.exp L) / Real.exp (L / 2) - psiAngleSignal L| ≤
      3 / (16 * L ^ 3) := by
  have ha := (tent_displacement hL).1
  have hc := RiemannXi.continuous_xiSample hRH ha (RiemannXi.angleCount (tentHeight L) + 1)
  exact
    psiTentSignal_error hRH hL hc.aestronglyMeasurable
      (RiemannXi.xiSample_error_mass hRH ha (Nat.succ_pos _))
      (fun _ ht => tent_sample_le hRH hL ht le_rfl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
