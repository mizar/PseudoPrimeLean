/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpColumns
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # Nonnegative arithmetic for the rounded column recurrence -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Translate a signed coordinate by 32 times the common binary scale. -/
def columnBias : ℕ :=
  32 <<< 80

/-- With both arguments shifted by columnBias, multiply, divide by the
degree j and round to the nearest shifted integer, using natural operations. -/
def columnAdvance (x d j : ℕ) : ℕ :=
  let den := j <<< 80
  (x * d + columnBias * (den + columnBias) + (den >>> 1) - (x + d) * columnBias) / den

/-- When the signed quotient is nonnegative, natural subtraction before
division gives the same quotient. This rules out truncated numerators. -/
private theorem div_cast {a b c : ℕ} (hc : 0 < (c : ℤ)) (h : 0 ≤ ((a : ℤ) - b) / c) :
    (↑((a - b) / c) : ℤ) = ((a : ℤ) - b) / c := by
  have hl := (Int.le_ediv_iff_mul_le hc).mp h
  rw [zero_mul] at hl
  rw [Int.natCast_ediv, Int.natCast_sub (Int.ofNat_le.mp (sub_nonneg.mp hl))]

/-- The unsigned update agrees with the signed nearest-integer recurrence
provided the shifted result is nonnegative and the degree is positive. -/
theorem column_advance_eq {x d j : ℕ} {a b : ℤ} (hx : (x : ℤ) = a + columnBias)
    (hd : (d : ℤ) = b + columnBias) (hj : 0 < j)
    (hr : 0 ≤ Analysis.chirpRound (a * b) (j * 2 ^ 79) + columnBias) :
    (columnAdvance x d j : ℤ) = Analysis.chirpRound (a * b) (j * 2 ^ 79) + columnBias := by
  let den := j <<< 80
  have he : (den : ℤ) = 2 * (j * 2 ^ 79 : ℤ) := by
    simp only [den, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hh : (↑(den >>> 1) : ℤ) = j * 2 ^ 79 := by
    rw [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, he, Nat.cast_pow, Nat.cast_ofNat, pow_one,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hp : 0 < (den : ℤ) := by
    rw [he]
    exact mul_pos two_pos (mul_pos (by exact_mod_cast hj) (pow_pos two_pos _))
  have hq :
    ((↑(x * d + columnBias * (den + columnBias) + (den >>> 1)) : ℤ) - ↑((x + d) * columnBias)) /
        den =
      Analysis.chirpRound (a * b) (j * 2 ^ 79) + columnBias := by
    simp only [Nat.cast_add, Nat.cast_mul, hx, hd, hh]
    rw [show
        (a + columnBias) * (b + columnBias) + columnBias * (den + (columnBias : ℤ)) + j * 2 ^ 79 -
            (a + columnBias + (b + columnBias)) * columnBias =
          a * b + j * 2 ^ 79 + (columnBias : ℤ) * den
        by ring,
      Int.add_mul_ediv_right _ _ hp.ne', he, Analysis.chirpRound]
  exact (div_cast hp (hq.symm ▸ hr)).trans hq

/-- Bounds on both components of a Taylor column follow from the
existing approximation error and the exact amplitude bound. -/
theorem column_coeff_bounds (p : ChirpColumn) {w z : ℂ} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p.start - w * meshChirp p.freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode (0, p.delta) - z‖ ≤ 1 / 2 ^ 80) (j : ℕ) (hj : j < 11) :
    |(p.coeff j).1| ≤ (columnBias : ℤ) ∧ |(p.coeff j).2| ≤ (columnBias : ℤ) := by
  have he := chirp_coeff_error hw hz hp hr hj
  have hm := (chirp_coeff_walk p.start p.freq hw hz hr 11).amplitude j hj
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add he hm)
  have ht : ‖chirpDecode (p.coeff j)‖ ≤ ((32 : ℤ) : ℝ) := hn.trans (by norm_num only)
  exact chirp_digit_bounds (B := 32) ht

/-- Append a high part above a low part of width k. -/
def columnJoin (x y k : ℕ) : ℕ :=
  x + (y <<< k)

/-- Encode the two shifted components of degree j in adjacent 100-bit fields. -/
def columnPair (p : ChirpColumn) (j : ℕ) : ℕ :=
  columnJoin ((p.coeff j).1 + columnBias).toNat ((p.coeff j).2 + columnBias).toNat 100

/-- Direct natural evaluation of n further updates following degree j.
Each new complex pair occupies 200 bits, starting with the lowest degree. -/
def columnSeries (x y d j : ℕ) : ℕ → ℕ
  | 0 => columnJoin x y 100
  | n + 1 =>
    columnJoin (columnJoin x y 100)
      (columnSeries (columnAdvance y (2 * columnBias - d) (j + 1)) (columnAdvance x d (j + 1)) d
        (j + 1) n)
      200

/-- The same block specified using the original signed coefficients. -/
def columnTerms (p : ChirpColumn) (j : ℕ) : ℕ → ℕ
  | 0 => columnPair p j
  | n + 1 => columnJoin (columnPair p j) (columnTerms p (j + 1) n) 200

/-- Reflecting a shifted residual around the bias encodes its negative. -/
private theorem reflect_delta {d : ℕ} {b : ℤ} (hd : (d : ℤ) = b + columnBias)
    (hb : b ≤ columnBias) : (↑(2 * columnBias - d : ℕ) : ℤ) = -b + columnBias := by
  have h : d ≤ 2 * columnBias := by
    apply Int.ofNat_le.mp
    rw [hd, Nat.cast_mul, Nat.cast_ofNat, two_mul]
    exact add_le_add_left hb _
  rw [Int.natCast_sub h, Nat.cast_mul, Nat.cast_ofNat, hd]
  ring

/-- For bounded coefficients, natural evaluation reproduces the signed
recurrence through degree ten, including the swap and sign change. -/
theorem column_series_eq (p : ChirpColumn) {d : ℕ} (hd : (d : ℤ) = p.delta + columnBias)
    (hb : p.delta ≤ columnBias)
    (hc : ∀ i < 11, |(p.coeff i).1| ≤ (columnBias : ℤ) ∧ |(p.coeff i).2| ≤ (columnBias : ℤ))
    (n j x y : ℕ) (hj : j + n < 11) (hx : (x : ℤ) = (p.coeff j).1 + columnBias)
    (hy : (y : ℤ) = (p.coeff j).2 + columnBias) : columnSeries x y d j n = columnTerms p j n := by
  induction n generalizing j x y with
  | zero => simp only [columnSeries, columnTerms, columnPair, ← hx, ← hy, Int.toNat_natCast]
  | succ n
    ih =>
    rw [columnSeries, columnTerms, columnPair, ← hx, ← hy, Int.toNat_natCast, Int.toNat_natCast]
    have hl : j + 1 + n < 11 := by
      rw [Nat.add_right_comm]; exact hj
    have ht := hc (j + 1) (lt_of_le_of_lt (Nat.le_add_right _ _) hl)
    have h1 := neg_le_iff_add_nonneg.mp (abs_le.mp ht.1).1
    have h2 := neg_le_iff_add_nonneg.mp (abs_le.mp ht.2).1
    have he :
      p.coeff (j + 1) =
        (Analysis.chirpRound ((p.coeff j).2 * -p.delta) (↑(j + 1 : ℕ) * 2 ^ 79),
          Analysis.chirpRound ((p.coeff j).1 * p.delta) (↑(j + 1 : ℕ) * 2 ^ 79)) := by
      simp only [ChirpColumn.coeff, chirpCoeff, chirpMulDiv, mul_zero, zero_sub, mul_neg, add_zero]
    rw [he] at h1 h2
    refine congrArg (fun v : ℕ ↦ columnJoin (columnJoin x y 100) v 200) (ih (j + 1) _ _ hl ?_ ?_)
    · rw [he]
      exact column_advance_eq hy (reflect_delta hd hb) (Nat.succ_pos _) h1
    · rw [he]
      exact column_advance_eq hx hd (Nat.succ_pos _) h2

/-- The starting error, residual accuracy and residual size suffice to
compute all eleven pairs with nonnegative arithmetic. The right side
is the signed specification used by the transform input theorem. -/
theorem column_series_of_start (p : ChirpColumn) {w z : ℂ} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p.start - w * meshChirp p.freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode (0, p.delta) - z‖ ≤ 1 / 2 ^ 80) (hd : 10000 * |p.delta| ≤ 15708 * 2 ^ 80) :
    columnSeries (p.start.1 + columnBias).toNat (p.start.2 + columnBias).toNat
        (p.delta + columnBias).toNat 0 10 =
      columnTerms p 0 10 := by
  have hb : |p.delta| ≤ (columnBias : ℤ) := by
    change |p.delta| ≤ (32 * 2 ^ 80 : ℤ)
    linarith only [hd]
  have hc := column_coeff_bounds p hw hz hp hr
  have h0 := hc 0 (by decide)
  refine
    column_series_eq p (Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hb).1))
      (abs_le.mp hb).2 hc 10 0 _ _ (by decide) ?_ ?_
  · exact Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp h0.1).1)
  · exact Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp h0.2).1)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
