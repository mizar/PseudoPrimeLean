/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSample
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevIncrement
public import PseudoPrime.Analysis.LogTentAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single real tent average without integer rounding -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Undamping the profile at nonnegative y leaves the ordinary
psi error at exp y. The indicator includes y = 0. -/
private theorem profile_undamped (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    psiProfile b y * Real.exp (b * y) = Chebyshev.psi (Real.exp y) - Real.exp y := by
  rw [psiProfile, Set.indicator_of_mem hy, psiDamped, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- The undamped signal is measurable because psi is monotone
and all other factors are continuous or an interval indicator. -/
private theorem profile_undamped_measurable (b : ℝ) :
    MeasureTheory.AEStronglyMeasurable (fun y => psiProfile b y * Real.exp (b * y)) := by
  have he := Real.continuous_exp.measurable
  have hp := (Chebyshev.psi_mono.measurable.comp he).sub he
  have hc : Continuous (fun y : ℝ => b * y) := continuous_const.mul continuous_id
  have hm := (hp.mul (he.comp hc.neg.measurable)).indicator (s := Set.Ici (0 : ℝ)) measurableSet_Ici
  exact (hm.mul (he.comp hc.measurable)).aestronglyMeasurable

/-- When h ≤ 1/8 the growth of exp over a logarithmic interval
of length 2h is at most 3h. Bound the exponential by 1/(1-2h)
and use the positive margin in the denominator. -/
theorem exp_tent_growth {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ 1 / 8) : Real.exp (2 * h) ≤ 1 + 3 * h := by
  have he : 2 * h < 1 := by linarith only [hw]
  refine (Real.exp_bound_div_one_sub_of_interval (mul_nonneg zero_le_two hh) he).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr he)]
  linarith only [mul_le_mul_of_nonneg_left hw hh, hh]

/-- On the initial tent of half-width at most 1/8, psi vanishes
and the real error has magnitude at most two. This uniform bound
applies without counting any primes. -/
private theorem profile_initial {h : ℝ} (hh : 0 ≤ h) (hw : h ≤ 1 / 8) (b y : ℝ) (hy : 0 < y)
    (ht : y < 2 * h) : |psiProfile b y * Real.exp (b * y)| ≤ 2 := by
  have hb := (Real.exp_le_exp.mpr ht.le).trans (exp_tent_growth hh hw)
  have he : Real.exp y < 2 := by linarith only [hb, hw]
  rw [profile_undamped b hy.le, Chebyshev.psi_eq_zero_of_lt_two he, zero_sub, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  exact he.le

/-- At a real x ≥ 1 and 0 ≤ h ≤ 1/8 every point of the translated
tent exponentiates to a value between x and x + 3hx. No restriction
on the floor of x or on the number of jumps is required. -/
private theorem exp_shifted_tent {x h y : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hw : h ≤ 1 / 8)
    (hl : 0 < y - Real.log x) (hu : y - Real.log x < 2 * h) :
    x ≤ Real.exp y ∧ Real.exp y - x ≤ 3 * h * x := by
  have hp := zero_lt_one.trans_le hx
  have he := (Real.exp_le_exp.mpr hu.le).trans (exp_tent_growth hh hw)
  rw [Real.exp_sub, Real.exp_log hp, div_le_iff₀ hp] at he
  exact ⟨(Real.log_le_iff_le_exp hp).mp (sub_nonneg.mp hl.le), by linarith only [he]⟩

/-- On the translated tent the variation about psi(x)-x is at
most (3hx+1)(log x+1) for 0 ≤ h ≤ 1/8, including at prime powers.
Apply the real interval estimate to the two exponentials. -/
private theorem profile_shifted {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hw : h ≤ 1 / 8) (b y : ℝ)
    (hl : 0 < y - Real.log x) (hu : y - Real.log x < 2 * h) :
    |psiProfile b y * Real.exp (b * y) - (Chebyshev.psi x - x)| ≤
      (3 * h * x + 1) * (Real.log x + 1) := by
  have hp := Real.log_nonneg hx
  obtain ⟨hy, hd⟩ := exp_shifted_tent hx hh hw hl hu
  rw [profile_undamped b (hp.trans (sub_nonneg.mp hl.le))]
  exact
    Arithmetic.psi_error_increment hx hy hd (le_add_of_nonneg_left hp)
      (by
        rw [Real.log_exp]; linarith only [hu, hw])

/-- For every real x ≥ 1, 0 < h ≤ 1/8 and 0 < a < 1/2 under RH,
one real integral differs from psi(x)-x by at most
(3hx+1)(log x+1)+2. Pair the two tents on their full supports.
This estimate uses no rounding or limiting process. -/
theorem psiMassIntegral_error (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2)
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hw : h ≤ 1 / 8) :
    |psiMassIntegral a (Real.log x) h - (Chebyshev.psi x - x)| ≤
      (3 * h * x + 1) * (Real.log x + 1) + 2 := by
  rw [psiMassIntegral, psiDensity_integral hRH ha hb hh.le (Real.log_nonneg hx)]
  simp only [← mul_assoc]
  exact
    Analysis.logTent_pair_error hh (profile_undamped_measurable (1 / 2 + a))
      (profile_shifted hx hh.le hw _) (profile_initial hh.le hw _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
