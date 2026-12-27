/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevFourier
public import PseudoPrime.Analysis.LogTent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact tent averages on a single Chebyshev step -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The half-width of the logarithmic interval between n and n+1.
For n ≥ 1 the tent centered in this interval uses one value of psi. -/
noncomputable def psiTentWidth (n : ℕ) : ℝ :=
  (Real.log ((n : ℝ) + 1) - Real.log n) / 2

/-- The half-width is positive for every positive integer by the
strict increase of log on the positive axis. -/
theorem psiTentWidth_pos {n : ℕ} (hn : 0 < n) : 0 < psiTentWidth n := by
  exact half_pos (sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr hn) (lt_add_one _)))

/-- For n ≥ 1 the same width fits at the initial point one.
Compare (n+1)/n with two before taking logs. -/
theorem psiTentWidth_le_one {n : ℕ} (hn : 0 < n) : psiTentWidth n ≤ psiTentWidth 1 := by
  have hp : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have he : (n : ℝ) + 1 ≤ 2 * n := by linarith only [hp]
  have hl := Real.log_le_log (add_pos (Nat.cast_pos.mpr hn) zero_lt_one) he
  rw [Real.log_mul two_ne_zero (Nat.cast_pos.mpr hn).ne'] at hl
  rw [psiTentWidth, psiTentWidth, Nat.cast_one, Real.log_one, one_add_one_eq_two]
  linarith only [hl]

/-- For a tent of half-width h no larger than the logarithmic
half-gap, every nonzero translated value corresponds to a point
whose exponential lies in [n,n+1). Endpoints require no convention. -/
private theorem psiTent_cell {n : ℕ} (hn : 0 < n) {h y : ℝ} (hh : 0 ≤ h) (hw : h ≤ psiTentWidth n)
    (ht : Analysis.logTent h (y - Real.log n) ≠ 0) :
    (n : ℝ) ≤ Real.exp y ∧ Real.exp y < (n : ℝ) + 1 := by
  obtain ⟨hl, hu⟩ := Analysis.logTent_mem hh ht
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [psiTentWidth] at hw
  rw [← Real.log_le_iff_le_exp hp, ← Real.lt_log_iff_exp_lt (add_pos hp zero_lt_one)]
  exact ⟨by linarith only [hl], by linarith only [hu, hw]⟩

/-- On one such cell, the damped signal times exp(by) reduces to
the undamped difference at the integer n. Rewrite psi using the
exact floor and cancel the real exponential factors. -/
private theorem psiProfile_cell {n : ℕ} (hn : 0 < n) {y : ℝ}
    (he : (n : ℝ) ≤ Real.exp y ∧ Real.exp y < (n : ℝ) + 1) (b : ℝ) :
    psiProfile b y * Real.exp (b * y) = Chebyshev.psi n - Real.exp y := by
  have hy : 0 ≤ y := Real.one_le_exp_iff.mp ((Nat.one_le_cast.mpr hn).trans he.1)
  have hf := Nat.floor_eq_on_Ico n (Real.exp y) he
  rw [psiProfile, Set.indicator_of_mem hy, psiDamped, Chebyshev.psi_eq_psi_coe_floor, hf, mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- A single translated tent times the weighted psi signal agrees
pointwise with an affine function of the exponential in local
coordinates. Outside the tent both expressions vanish. -/
private theorem psiProfile_tent {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ psiTentWidth n)
    (b y : ℝ) :
    psiProfile b y * Real.exp (b * y) * Analysis.logTent h (y - Real.log n) =
      (Chebyshev.psi n - n * Real.exp (y - Real.log n)) * Analysis.logTent h (y - Real.log n) := by
  by_cases ht : Analysis.logTent h (y - Real.log n) = 0
  · rw [ht, mul_zero, mul_zero]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [psiProfile_cell hn (psiTent_cell hn hh hw ht), Real.exp_sub, Real.exp_log hp,
    mul_div_cancel₀ _ hp.ne']

/-- The weighted tent on the real line with an arbitrary shift is
integrable by compact support. Translate the continuous affine factor
together with the tent to keep the bounds independent of the shift. -/
private theorem psiTent_integrable {h : ℝ} (hh : 0 ≤ h) (A B u : ℝ) :
    MeasureTheory.Integrable
      (fun y => (A - B * Real.exp (y - u)) * Analysis.logTent h (y - u)) := by
  have hc : Continuous (fun y => A - B * Real.exp y) :=
    continuous_const.sub (continuous_const.mul Real.continuous_exp)
  have hi := (Analysis.integrable_logTent_mul hh hc).comp_sub_right u
  simpa only [mul_comm (Analysis.logTent h _)] using hi

/-- For an integer n ≥ 1 the integral of the weighted signal over
the translated tent is exactly psi(n) h² minus n (exp h - 1)².
Evaluate the two explicit moments after translating by log n. -/
private theorem psiTent_integral {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ psiTentWidth n)
    (b : ℝ) :
    (∫ y : ℝ, psiProfile b y * Real.exp (b * y) * Analysis.logTent h (y - Real.log n)) =
      Chebyshev.psi n * h ^ 2 - n * (Real.exp h - 1) ^ 2 := by
  simp only [psiProfile_tent hn hh hw]
  exact
    (MeasureTheory.integral_sub_right_eq_self
          (fun y => (Chebyshev.psi n - n * Real.exp y) * Analysis.logTent h y) (Real.log n)).trans
      (Analysis.integral_logTent_affine hh _ _)

/-- The translated weighted profile is integrable on the whole
line since it agrees with the integrable affine-weighted tent. -/
private theorem psiProfile_tent_integrable {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h)
    (hw : h ≤ psiTentWidth n) (b : ℝ) :
    MeasureTheory.Integrable
      (fun y => psiProfile b y * Real.exp (b * y) * Analysis.logTent h (y - Real.log n)) := by
  simp only [psiProfile_tent hn hh hw]
  exact psiTent_integrable hh _ _ _

/-- For n ≥ 1 and a common width h up to half its logarithmic gap,
the difference of the two weighted tent averages is
psi(n) h² - (n - 1)(exp h - 1)². The first average is centered
in the initial cell where psi is zero. No RH assumption is needed. -/
theorem psiProfile_tent_difference {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h)
    (hw : h ≤ psiTentWidth n) (b : ℝ) :
    (∫ y : ℝ,
        psiProfile b y *
          (Real.exp (b * y) * (Analysis.logTent h (y - Real.log n) - Analysis.logTent h y))) =
      Chebyshev.psi n * h ^ 2 - (n - 1 : ℝ) * (Real.exp h - 1) ^ 2 := by
  have h1 := hw.trans (psiTentWidth_le_one hn)
  have hi := psiProfile_tent_integrable Nat.one_pos hh h1 b
  have he := psiTent_integral Nat.one_pos hh h1 b
  simp only [Nat.cast_one, Real.log_one, sub_zero, Chebyshev.psi_one] at hi he
  simp only [← mul_assoc, mul_sub]
  rw [MeasureTheory.integral_sub (psiProfile_tent_integrable hn hh hw b) hi,
    psiTent_integral hn hh hw, he]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
