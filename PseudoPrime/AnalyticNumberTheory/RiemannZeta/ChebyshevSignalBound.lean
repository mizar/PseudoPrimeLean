/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTentSignal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inclusive cutoffs for the xi signal comparison -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At each x ≥ exp(60), an error of at most 3/(16L³) for a
normalized signal at L = log x gives the corresponding absolute
bound for psi(x)-x. Cancel the positive real square root. -/
private theorem psi_le_of_tent_signal {x : ℝ} (hx : Real.exp 60 ≤ x) {F : ℝ → ℝ}
    (hf :
      ∀ L ≥ 60,
        |(Chebyshev.psi (Real.exp L) - Real.exp L) / Real.exp (L / 2) - F L| ≤ 3 / (16 * L ^ 3)) :
    |Chebyshev.psi x - x| ≤ (|F (Real.log x)| + 3 / (16 * Real.log x ^ 3)) * Real.sqrt x := by
  have hp := (Real.exp_pos _).trans_le hx
  have he := hf (Real.log x) ((Real.le_log_iff_exp_le hp).mpr hx)
  rw [Real.exp_half, Real.exp_log hp] at he
  have hq := abs_sub_le ((Chebyshev.psi x - x) / Real.sqrt x) (F (Real.log x)) 0
  rw [sub_zero, sub_zero] at hq
  replace hq := hq.trans (add_le_add_left he _)
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hp), div_le_iff₀ (Real.sqrt_pos.mpr hp),
    add_comm] at hq
  exact hq

/-- Under RH for every real x ≥ exp(60), the absolute error of
psi is at most sqrt(x) times the absolute two-norm integral at
L = log x plus 3/(16L³) inside the same factor. This comparison
is independent of zero tables and external moment estimates. -/
theorem psi_le_secant_signal (hRH : RiemannHypothesis) {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |Chebyshev.psi x - x| ≤
      (|psiSecantSignal (Real.log x)| + 3 / (16 * Real.log x ^ 3)) * Real.sqrt x := by
  exact psi_le_of_tent_signal hx fun _ hL => psiSecantSignal_error hRH hL

/-- Under RH for every real x ≥ exp(60) the bounded angular
samples give the same accuracy as the two-norm integral. This
uses one fixed count at L = log x, independent of height. -/
theorem psi_le_angle_signal (hRH : RiemannHypothesis) {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |Chebyshev.psi x - x| ≤
      (|psiAngleSignal (Real.log x)| + 3 / (16 * Real.log x ^ 3)) * Real.sqrt x := by
  exact psi_le_of_tent_signal hx fun _ hL => psiAngleSignal_error hRH hL

/-- A coefficient slack of 3/(16S³) absorbs the normalized
error for any L ≥ S ≥ 60 on a scale of size at least one. This
arithmetic comparison works in both directions. -/
private theorem tent_signal_slack {S L q F C D : ℝ} (hS : 60 ≤ S) (hL : S ≤ L) (hq : 1 ≤ q)
    (hf : F ≤ C * q) (hd : C + 3 / (16 * S ^ 3) ≤ D) : F + 3 / (16 * L ^ 3) ≤ D * q := by
  have hs : 0 < S := by linarith only [hS]
  have hp : 0 < 16 * S ^ 3 := mul_pos (by norm_num only) (pow_pos hs _)
  have he :=
    div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 3) hp
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hL 3) (by norm_num only))
  have hm := le_mul_of_one_le_right (div_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hp.le) hq
  linarith only [he, hf, hm, mul_le_mul_of_nonneg_right hd (zero_le_one.trans hq)]

/-- At an arbitrary S ≥ 60, let Q be at least one on [S,∞).
Under RH the bound C Q(L) for the two-sample integral on that ray
gives D sqrt(x) Q(log x) for every x ≥ exp S, provided the explicit
slack D-C is at least 3/(16S³). No monotonicity of Q is needed. -/
theorem psi_of_secant_signal (hRH : RiemannHypothesis) {S C D : ℝ} (hS : 60 ≤ S) {Q : ℝ → ℝ}
    (hq : ∀ L ≥ S, 1 ≤ Q L) (hd : C + 3 / (16 * S ^ 3) ≤ D)
    (hf : ∀ L ≥ S, |psiSecantSignal L| ≤ C * Q L) :
    ∀ x ≥ Real.exp S, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x) := by
  intro x hx
  have hp := (Real.exp_pos _).trans_le hx
  have hl := (Real.le_log_iff_exp_le hp).mpr hx
  have hm := tent_signal_slack hS hl (hq _ hl) (hf _ hl) hd
  rw [mul_right_comm D]
  exact
    (psi_le_secant_signal hRH ((Real.exp_le_exp.mpr hS).trans hx)).trans
      (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg x))

/-- If the absolute psi error is at most C sqrt(x) Q(log x)
throughout x ≥ exp S, with S ≥ 60 and Q ≥ 1 on the logarithmic
ray, then under RH the absolute two-sample integral is at most
D Q(L) for each L ≥ S and every D ≥ C+3/(16S³). Divide by the
positive square root and use the reverse triangle inequality. -/
theorem secant_signal_of_psi (hRH : RiemannHypothesis) {S C D : ℝ} (hS : 60 ≤ S) {Q : ℝ → ℝ}
    (hq : ∀ L ≥ S, 1 ≤ Q L) (hd : C + 3 / (16 * S ^ 3) ≤ D)
    (hf : ∀ x ≥ Real.exp S, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∀ L ≥ S, |psiSecantSignal L| ≤ D * Q L := by
  intro L hl
  have hx := hf (Real.exp L) (Real.exp_le_exp.mpr hl)
  rw [Real.log_exp, ← Real.exp_half, mul_right_comm C, ← div_le_iff₀ (Real.exp_pos _)] at hx
  have he := psiSecantSignal_error hRH (hS.trans hl)
  have ha :=
    abs_sub_le (psiSecantSignal L) ((Chebyshev.psi (Real.exp L) - Real.exp L) / Real.exp (L / 2)) 0
  rw [sub_zero, sub_zero, abs_sub_comm, add_comm, abs_div, abs_of_pos (Real.exp_pos _)] at ha
  exact ha.trans ((add_le_add_right he _).trans (tent_signal_slack hS hl (hq _ hl) hx hd))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
