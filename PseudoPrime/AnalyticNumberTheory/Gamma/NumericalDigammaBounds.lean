/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma
public import PseudoPrime.Analysis.EulerMascheroniBounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical bounds for the uniform digamma error

The inverse-square majorant has a Basel-sum value and an explicit bound of eight.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The uniform digamma error majorant equals four times the Basel sum π²/6.
Shift away its zero term and factor out four. This identifies the previously
unspecified summable error with an explicit constant. -/
theorem digammaLogErrorBound_eq_pi_sq : digammaLogErrorBound = 4 * (Real.pi ^ 2 / 6) := by
  have he := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq] at he
  norm_num only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, zero_add] at he
  have hshift : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    simpa only [Nat.cast_add, Nat.cast_one] using he.symm
  unfold digammaLogErrorBound
  calc
    (∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2) = ∑' n : ℕ, 4 * (1 / ((n : ℝ) + 1) ^ 2) :=
      tsum_congr (fun n ↦ (mul_one_div _ _).symm)
    _ = 4 * (Real.pi ^ 2 / 6) := by rw [tsum_mul_left, hshift]

/-- The uniform digamma error majorant is at most eight. Use the Basel identity
and the certified upper bound for π. This supplies a concrete archimedean constant
for the signed Poisson comparison. -/
theorem digammaLogErrorBound_le_eight : digammaLogErrorBound ≤ 8 := by
  rw [digammaLogErrorBound_eq_pi_sq]
  nlinarith only [Real.pi_lt_d2, Real.pi_pos]

/-- Digamma's real part is monotone on the positive real axis. Subtract the
convergent reciprocal series and compare each positive reciprocal. This allows
archimedean corrections to be controlled by explicit endpoint values. -/
theorem re_digamma_mono_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Complex.digamma (a : ℂ)).re ≤ (Complex.digamma (b : ℂ)).re := by
  have hb := ha.trans_le hab
  have h := digamma_sub_eq_resolventSeries (s := (b : ℂ)) (t := (a : ℂ)) hb ha
  have hs := summable_resolventDifference (s := (a : ℂ)) (t := (b : ℂ)) ha.le hb.le
  have hr := congrArg Complex.re h
  rw [Complex.sub_re, Complex.re_tsum hs] at hr
  have hn : 0 ≤ ∑' n : ℕ, (1 / ((a : ℂ) + n) - 1 / ((b : ℂ) + n)).re := by
    apply tsum_nonneg
    intro n
    have ha' : 0 < a + n := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha' (add_le_add_left hab _))
  linarith only [hr, hn]

end PseudoPrime.AnalyticNumberTheory.Gamma
