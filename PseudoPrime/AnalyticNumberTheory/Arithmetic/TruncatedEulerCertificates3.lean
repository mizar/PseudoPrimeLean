/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RationalPowerBounds
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Rational certificates for finite Dirichlet prefixes and Euler bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Check positive rational base, nonnegative endpoints, nonzero natural denominator
and two integer-power inequalities. A true result certifies a negative rational
real-power interval through the soundness theorem. -/
def rationalPowerIntervalCheck (b lo hi : ℚ) (p d : ℕ) : Bool :=
  decide (0 < b ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ d ≠ 0 ∧ lo ^ d * b ^ p ≤ 1 ∧ 1 ≤ hi ^ d * b ^ p)

/-- A successful power check encloses b^(-p/d) in the proposed real interval.
Cast the rational inequalities and apply integer-power endpoint certification.
This turns exact rational computations into analytic inequalities. -/
theorem rationalPowerIntervalCheck_sound {b lo hi : ℚ} {p d : ℕ}
    (h : rationalPowerIntervalCheck b lo hi p d = true) :
    (b : ℝ) ^ (-(p : ℝ) / (d : ℝ)) ∈ Set.Icc (lo : ℝ) (hi : ℝ) := by
  have hc : 0 < b ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ d ≠ 0 ∧ lo ^ d * b ^ p ≤ 1 ∧ 1 ≤ hi ^ d * b ^ p :=
    of_decide_eq_true h
  have hl := (Rat.cast_le (K := ℝ)).mpr hc.2.2.2.2.1
  have hu := (Rat.cast_le (K := ℝ)).mpr hc.2.2.2.2.2
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_one] at hl hu
  exact
    Analysis.negRationalPower_mem_Icc ((Rat.cast_pos (K := ℝ)).mpr hc.1)
      ((Rat.cast_nonneg (K := ℝ)).mpr hc.2.1) ((Rat.cast_nonneg (K := ℝ)).mpr hc.2.2.1) p hc.2.2.2.1
      hl hu

end PseudoPrime.AnalyticNumberTheory.Arithmetic
