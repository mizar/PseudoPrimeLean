/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpProjection
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # A grouped test with an individual fallback -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At row r the signed offsets range from 32r - 2048 to 32r - 2017.
Use their central integer 32r - 2032 to approximate the eleven powers. -/
def chirpCenter (r : ℕ) : ℤ :=
  32 * (r : ℤ) - 2032

/-- Nearest integer to G times the j-th power of the row midpoint
divided by 2048. Doubling the numerator handles degree zero as well. -/
def chirpWeight (G r j : ℕ) : ℤ :=
  Analysis.chirpRound (2 * G * chirpCenter r ^ j) (2048 ^ j)

/-- One set of descending integer weights for the row, shared across
all blocks with the same denominator G. -/
def chirpWeights (G r : ℕ) : List ℤ :=
  (List.range 11).map fun j ↦ chirpWeight G r (10 - j)

/-- Test the two projections of a row of 32 samples. If a strip fails,
use its shifted digits to select just the individual samples that need Horner evaluation. -/
def chirpGroup (ps : List ChirpLayer) (u v : ChirpWord) (G t r : ℕ) : Bool :=
  let s := (2048 + 32 * r) % 4096
  let ws := chirpWeights G r
  chirpStrips ps ws s ||
    (List.range 32).all fun j ↦
      chirpDiagonalSlot (chirpProject ps ws s) j || chirpWordCheck ps u v t (32 * r + j)

/-- For a passing row and j below 32, either both strip bounds hold for the
whole row or its j-th digit, or the exact sample check at that index succeeds. -/
theorem chirp_group_cases {ps : List ChirpLayer} {u v : ChirpWord} {G t r j : ℕ}
    (hs : chirpGroup ps u v G t r = true) (hj : j < 32) :
    (chirpStrips ps (chirpWeights G r) ((2048 + 32 * r) % 4096) = true ∨
        chirpDiagonalSlot (chirpProject ps (chirpWeights G r) ((2048 + 32 * r) % 4096)) j = true) ∨
      chirpWordCheck ps u v t (32 * r + j) = true := by
  simp only [chirpGroup, Bool.or_eq_true] at hs
  rcases hs with h | h
  · exact .inl (.inl h)
  · have hi := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    exact (Bool.or_eq_true_iff.mp hi).imp_left Or.inr

/-- At every local index the row center is within 16 steps. This is
the geometric error budget for replacing the sample argument. -/
theorem chirp_center_dist {r j : ℕ} (hj : j < 32) :
    |(↑(32 * r + j : ℕ) : ℤ) - 2048 - chirpCenter r| ≤ 16 := by
  have hh : (j : ℤ) < 32 := by exact_mod_cast hj
  rw [chirpCenter, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith only [Int.natCast_nonneg j], by linarith only [hh]⟩

/-- The midpoint power used in the packed projections is accurate to
half an integer unit before dividing by the scale G. -/
theorem chirp_weight_error (G r j : ℕ) :
    |(chirpWeight G r j : ℝ) - G * ((chirpCenter r : ℝ) / 2048) ^ j| ≤ 1 / 2 := by
  have h := round_residual (2 * G * chirpCenter r ^ j) (2048 ^ j) (pow_pos (by decide) _)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow, Int.cast_pow,
    Int.cast_ofNat] at h
  have hp : (0 : ℝ) < 2048 ^ j := pow_pos (by norm_num only) _
  rw [div_pow, ← mul_div_assoc, sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    chirpWeight]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩

/-- Every row midpoint is in the normalized interval [-1,1]. -/
theorem chirp_center_le {r : ℕ} (hr : r < 128) : |(chirpCenter r : ℝ) / 2048| ≤ 1 := by
  have h : (r : ℝ) ≤ 127 := by exact_mod_cast (Nat.le_of_lt_succ hr)
  rw [chirpCenter, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_ofNat]
  exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) r], by linarith only [h]⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
