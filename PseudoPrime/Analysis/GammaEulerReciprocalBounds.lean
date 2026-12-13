/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Elementary bounds on the signed cubic polynomial -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Input: a nonnegative real u. Claim: the retained cubic is at most one fifth.
Proof: use the nonnegative product (u-3/5)^2 (u+3/10).
Role: absorb the large positive node using the negative node. -/
theorem gamma_signed_cubic_le_one_fifth (u : ℝ) (hu : 0 ≤ u) :
    (144548748 / 100000000 : ℝ) * u ^ 2 - (156741759 / 100000000 : ℝ) * u ^ 3 ≤ 1 / 5 := by
  have h := mul_nonneg (sq_nonneg (u - 3 / 5)) (show 0 ≤ u + 3 / 10 by linarith only [hu])
  nlinarith only [h]

/-- Input: t in [0,1]. Claim: the signed Euler polynomial is at most three halves.
Proof: retain the negative degree-36 term and apply the cubic bound to t^12.
Role: certify a reciprocal envelope without discarding all negative coefficients. -/
theorem gamma_signed_polynomial_le_three_halves (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (56157519 * t + 16846179 * t ^ 6 + 52329992 * t ^ 10 + 144548748 * t ^ 24 - 206770197 * t ^ 36 -
              10561870 * t ^ 54 +
            50028438 * t ^ 80 -
          8311425 * t ^ 130) /
        (100000000 : ℝ) ≤
      3 / 2 := by
  have h6 : t ^ 6 ≤ 1 := pow_le_one₀ ht ht1
  have h10 : t ^ 10 ≤ 1 := pow_le_one₀ ht ht1
  have h44 : t ^ 44 ≤ 1 := pow_le_one₀ ht ht1
  have h80 : t ^ 80 ≤ t ^ 36 := by
    calc
      _ = t ^ 36 * t ^ 44 := by ring
      _ ≤ t ^ 36 * 1 := mul_le_mul_of_nonneg_left h44 (pow_nonneg ht 36)
      _ = _ := mul_one _
  have hc := gamma_signed_cubic_le_one_fifth (t ^ 12) (pow_nonneg ht 12)
  have he2 : (t ^ 12) ^ 2 = t ^ 24 := by ring
  have he3 : (t ^ 12) ^ 3 = t ^ 36 := by ring
  rw [he2, he3] at hc
  nlinarith only [ht1, h6, h10, h80, hc, pow_nonneg ht 54, pow_nonneg ht 130]

end PseudoPrime.Analysis
