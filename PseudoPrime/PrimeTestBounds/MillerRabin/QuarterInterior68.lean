/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorReduced
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCommonLow

/-! # Interior witness at common scale 68 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At common scale 68, the explicit interior lower bound exceeds the
principal and conductor cost. Certified exponential, square-root and
logarithm estimates prove the strict scalar gap. -/
theorem quarter_interior_gap68 :
    (32 - Real.log ((34 : ℝ) ^ 2)) * 68 + (137 / 330 : ℝ) * (34 + (34 : ℝ)⁻¹) +
        (4 / 15 : ℝ) * (Real.sqrt 34 + (Real.sqrt 34)⁻¹) +
        15 / 11 <
      (100 - 4 * Real.log ((34 : ℝ) ^ 2)) * 34 -
        (19 / 30 : ℝ) * (156 - 6 * Real.log ((34 : ℝ) ^ 2)) * Real.sqrt 34 -
        ((98717 / 12000 : ℝ) * (48 - Real.log ((34 : ℝ) ^ 2) - Real.log 16) - 59 / 5) := by
  have he : (34 : ℝ) ≤ Real.exp (3527 / 1000 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 3527 / 1000) 20
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
      Nat.cast_one, pow_zero, pow_succ] at h
    linarith only [h]
  have hlog : Real.log 34 ≤ (3527 / 1000 : ℝ) := (Real.log_le_iff_le_exp (by norm_num only)).2 he
  have hs : Real.sqrt 34 ≤ (5831 / 1000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩
  have hslo : (58 / 10 : ℝ) ≤ Real.sqrt 34 :=
    (Real.le_sqrt (by norm_num only) (by norm_num only)).2 (by norm_num only)
  have hinv : (Real.sqrt 34)⁻¹ ≤ (5 / 29 : ℝ) := by
    have h :=
      (inv_le_inv₀ (Real.sqrt_pos.2 (by norm_num only : (0 : ℝ) < 34))
            (by norm_num only : (0 : ℝ) < 58 / 10)).2
        hslo
    norm_num only [show (58 / 10 : ℝ)⁻¹ = 5 / 29 by norm_num only] at h
    exact h
  have hlog16 : (277 / 100 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num only, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have hprod :=
    mul_nonneg (show 0 ≤ 5831 / 1000 - Real.sqrt 34 by linarith only [hs])
      (show 0 ≤ (156 : ℝ) - 12 * Real.log 34 by linarith only [hlog])
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hlog, hs, hslo, hinv, hlog16, hprod]

end PseudoPrime.PrimeTestBounds.MillerRabin
