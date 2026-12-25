/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSeries
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSeries
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpReadout

/-! # A single rounded complex rotation on translated natural coordinates -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Combine the positive and negative parts of a product numerator,
round at scale 2^80 and translate by the common column bias. -/
def rotationRound (u v : ℕ) : ℕ :=
  (u + columnBias * 2 ^ 80 + 2 ^ 79 - v) / 2 ^ 80

/-- Rotate the translated pair (x,y) by the translated multiplier (a,b).
The bias terms cancel before rounding, separately for the real and
imaginary coordinates. Each subtraction has a nonnegative result
when the true rounded coordinate fits in the translated range. -/
def columnRotate (x y a b : ℕ) : ℕ × ℕ :=
  (rotationRound (x * a + (y + b) * columnBias) (y * b + (x + a) * columnBias),
    rotationRound (x * b + y * a + 2 * columnBias ^ 2) ((x + y + a + b) * columnBias))

/-- A nonnegative translated result ensures natural subtraction
before division computes the original signed nearest integer. -/
private theorem rotation_round_eq (u v : ℕ) (z : ℤ) (he : (u : ℤ) - v = z)
    (hr : 0 ≤ Analysis.chirpRound z (2 ^ 79) + columnBias) :
    (rotationRound u v : ℤ) = Analysis.chirpRound z (2 ^ 79) + columnBias := by
  have hq :
    ((↑(u + columnBias * 2 ^ 80 + 2 ^ 79 : ℕ) : ℤ) - v) / ↑(2 ^ 80 : ℕ) =
      Analysis.chirpRound z (2 ^ 79) + columnBias := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (u : ℤ) + columnBias * 2 ^ 80 + 2 ^ 79 - v = z + 2 ^ 79 + (columnBias : ℤ) * 2 ^ 80 by
        rw [← he]; ring,
      Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ^ 80 ≠ 0), Analysis.chirpRound]
    rfl
  exact (div_cast (by decide : 0 < (↑(2 ^ 80 : ℕ) : ℤ)) (hq.symm ▸ hr)).trans hq

/-- Translate an integer pair to nonnegative coordinates for the
rotation and Taylor passes. Negative inputs below the bias are excluded
by the hypotheses of the correctness theorem. -/
def columnShift (p : ℤ × ℤ) : ℕ × ℕ :=
  ((p.1 + columnBias).toNat, (p.2 + columnBias).toNat)

/-- Both components are within the representable translated range. -/
def ColumnFits (p : ℤ × ℤ) : Prop :=
  |p.1| ≤ (columnBias : ℤ) ∧ |p.2| ≤ (columnBias : ℤ)

/-- Provided the two inputs and output fit, the two natural updates
produce exactly the shifted result of a single signed rotation. -/
theorem column_rotate_eq {p q : ℤ × ℤ} (hp : ColumnFits p) (hq : ColumnFits q)
    (hr : ColumnFits (chirpMulDiv p q 1)) :
    columnRotate (columnShift p).1 (columnShift p).2 (columnShift q).1 (columnShift q).2 =
      columnShift (chirpMulDiv p q 1) := by
  have he (z : ℤ) (hz : |z| ≤ (columnBias : ℤ)) : ((z + columnBias).toNat : ℤ) = z + columnBias :=
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hz).1)
  simp only [columnRotate, columnShift, chirpMulDiv, ColumnFits, Nat.cast_one, one_mul] at hr ⊢
  apply Prod.ext
  · apply Int.ofNat_inj.mp
    rw [he _ hr.1]
    refine rotation_round_eq _ _ _ ?_ (neg_le_iff_add_nonneg.mp (abs_le.mp hr.1).1)
    simp only [Nat.cast_add, Nat.cast_mul, he _ hp.1, he _ hp.2, he _ hq.1, he _ hq.2]
    ring
  · apply Int.ofNat_inj.mp
    rw [he _ hr.2]
    refine rotation_round_eq _ _ _ ?_ (neg_le_iff_add_nonneg.mp (abs_le.mp hr.2).1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he _ hp.1, he _ hp.2,
      he _ hq.1, he _ hq.2]
    ring

/-- A decoded pair of norm at most 32 is representable in both components. -/
theorem column_fits_of_norm {p : ℤ × ℤ} (h : ‖chirpDecode p‖ ≤ 32) : ColumnFits p := by
  exact chirp_digit_bounds (B := 32) (by simpa only [Int.cast_ofNat, chirpDecode] using h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
