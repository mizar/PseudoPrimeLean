/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ScaledRationalPhase
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.IntervalCases

/-! # Rational certificates for centered phase contributions -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For phases up to 4096, 24 Taylor terms and twelve rounded squares on the
decimal grid of denominator 10^20 enclose both real trigonometric components. -/
theorem scaledPhase_trig_bounds (v : ℚ) (hv : |(v : ℝ)| ≤ 4096) :
    let w := Analysis.rationalScaledPhase (10 ^ 20) v 24 12
    let ε : ℝ := 2125763 / 10 ^ 20
    |Real.cos (v : ℝ) - (w.1 : ℝ)| ≤ ε ∧ |Real.sin (v : ℝ) - (w.2 : ℝ)| ≤ ε := by
  have hred : |((v / (2 : ℚ) ^ 12 : ℚ) : ℝ)| ≤ 1 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hred 24
  have h :=
    Analysis.norm_scaled_phase_error (by norm_num only : 0 < 10 ^ 20) v 24 12
      (by
        norm_num only; linarith only [hred])
      (by
        norm_num only [Nat.factorial] at hp ⊢; nlinarith only [hp])
      (by
        intro j hj
        interval_cases j <;>
          norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
            Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast])
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [mul_comm Complex.I, Complex.exp_mul_I] at hr hi
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, ← Complex.ofReal_ratCast, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, zero_add, neg_zero, add_zero,
    Analysis.rationalComplexCast] at hr hi
  dsimp only
  norm_num only
  exact ⟨hr, hi⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
