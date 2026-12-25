/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMesh
public import PseudoPrime.Analysis.ScaledRationalPhase

/-! # Certified rational starts of a phase grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A rounded complex exponential for all arguments from the
grid origins and first steps. The input is reduced by 2^28, then
19 Taylor terms and 28 rounded squarings are used. -/
@[expose]
def phaseSeedExp (v : ℚ) : ℚ × ℚ :=
  Analysis.rationalScaledPhase (10 ^ 39) v 19 28

/-- The error of the rounded seed exponential is at most 10^(-25)
for |v| ≤ 13,000,000. This covers all five grids with one budget. -/
theorem phase_seed_exp_le (v : ℚ) (hv : |(v : ℝ)| ≤ 13000000) :
    ‖Complex.exp (↑(v : ℝ) * Complex.I) - Analysis.rationalComplexCast (phaseSeedExp v)‖ ≤
      1 / 10 ^ 25 := by
  have hr : |((v / (2 : ℚ) ^ 28 : ℚ) : ℝ)| ≤ 1 / 20 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hr 19
  have hs (j : ℕ) (hj : j < 28) : (Analysis.roundedSquareBudget (10 ^ 39) j : ℝ) ≤ 1 := by
    have ht := pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 3) hj.le
    norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at ht ⊢
    linarith only [ht]
  have he :=
    Analysis.norm_scaled_phase_error (by decide : 0 < 10 ^ 39) v 19 28
      (by
        norm_num only; linarith only [hr])
      (by
        norm_num only [Nat.factorial] at hp ⊢; linarith only [hp])
      hs
  rw [Complex.ofReal_ratCast, mul_comm]
  apply he.trans
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
