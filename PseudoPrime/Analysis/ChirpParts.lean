/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ChirpRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed arithmetic for phase grids and endpoint corrections -/

public section

namespace PseudoPrime.Analysis

/-- Decoding componentwise addition gives the sum of the signed values
by rearranging the four terms. -/
theorem net_add (a b : ℕ × ℕ) : chirpNet (chirpAddParts a b) = chirpNet a + chirpNet b := by
  change (↑(a.1 + b.1) : ℤ) - ↑(a.2 + b.2) = (↑a.1 - ↑a.2) + (↑b.1 - ↑b.2)
  rw [Nat.cast_add, Nat.cast_add]
  ring

/-- Decoding either branch gives multiplication by x. For negative x the
exchange of components supplies the minus sign. -/
theorem net_scale (a : ℕ × ℕ) (x : ℤ) : chirpNet (chirpScaleParts a x) = x * chirpNet a := by
  cases x with
  | ofNat n =>
    change (↑(a.1 * n) : ℤ) - ↑(a.2 * n) = ↑n * (↑a.1 - ↑a.2)
    rw [Nat.cast_mul, Nat.cast_mul]
    ring
  | negSucc
    n =>
    change (↑(a.2 * (n + 1)) : ℤ) - ↑(a.1 * (n + 1)) = -(↑(n + 1 : ℕ)) * (↑a.1 - ↑a.2)
    rw [Nat.cast_mul, Nat.cast_mul]
    ring

/-- For a positive half-denominator b, rounding with the offset b − 1 after
negation gives the negative of the original rounding. Use both Euclidean quotient bounds. -/
private theorem neg_round (w : ℤ) {b : ℤ} (hb : 0 < b) :
    (-w + (b - 1)) / (2 * b) = -chirpRound w b := by
  have hp := mul_pos (by decide : (0 : ℤ) < 2) hb
  have ha := (Int.ediv_eq_iff_of_pos hp).mp (rfl : (w + b) / (2 * b) = chirpRound w b)
  unfold chirpRound
  apply (Int.ediv_eq_iff_of_pos hp).mpr
  constructor
  · linarith only [Int.add_one_le_iff.mpr ha.2]
  · linarith only [ha.1]

/-- Taking the nonnegative part commutes with division by a positive natural.
For negative inputs the quotient is negative and both nonnegative parts vanish. -/
theorem div_nonneg_part (z : ℤ) {d : ℕ} (hd : 0 < d) : z.toNat / d = (z / (d : ℤ)).toNat := by
  rcases le_or_gt 0 z with h | h
  · have he := Int.natCast_ediv z.toNat d
    rw [Int.toNat_of_nonneg h] at he
    rw [← he, Int.toNat_natCast]
  · have he : z / (d : ℤ) < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (show 0 < (d : ℤ) by exact_mod_cast hd), zero_mul]
      exact h
    rw [Int.toNat_of_nonpos h.le, Nat.zero_div, Int.toNat_of_nonpos he.le]

/-- At a positive half-denominator b the two natural quotients are the two
parts of the signed rounded result. In particular the negative tie uses b − 1. -/
theorem net_round (a : ℕ × ℕ) {b : ℕ} (hb : 0 < b) :
    chirpNet (chirpRoundParts a b) = chirpRound (chirpNet a) b := by
  have hp := mul_pos (by decide : (0 : ℕ) < 2) hb
  change (↑((a.1 + b - a.2) / (2 * b)) : ℤ) - ↑((a.2 + (b - 1) - a.1) / (2 * b)) = _
  rw [← Int.toNat_sub, ← Int.toNat_sub, div_nonneg_part _ hp, div_nonneg_part _ hp, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
  have hx : (a.1 : ℤ) + b - a.2 = chirpNet a + b := by
    unfold chirpNet
    ring
  have hy : (a.2 : ℤ) + (b - 1 : ℤ) - a.1 = -chirpNet a + (b - 1 : ℤ) := by
    unfold chirpNet
    ring
  rw [hx, hy, neg_round _ (show 0 < (b : ℤ) by exact_mod_cast hb)]
  exact Int.toNat_sub_toNat_neg _

end PseudoPrime.Analysis
