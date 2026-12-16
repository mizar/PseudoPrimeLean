/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSquare
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaBudget

/-! # Autocorrelation by a single signed integer square -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A symmetric sequence of N signed heights bounded by A, small enough
that each convolution coefficient fits strictly inside a signed 96-bit digit.
The symmetry converts the lower half of the square to grid lags. -/
structure MirrorGrid (N : ℕ) (z : ℕ → ℤ) (A : ℕ) : Prop where
  mirror : ∀ i < N, z (N - 1 - i) = z i
  bound : ∀ i < N, |z i| ≤ (A : ℤ)
  size : N * A ^ 2 < 2 ^ 95

/-- Decode the lag k from the square v of the packed heights. A single
geometric offset centers all digits. Lags beyond the support are zero. -/
def squareLag (N : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  let B : ℕ := 2 ^ 96
  let H : ℤ := 2 ^ 95
  let offset := H * (↑((B ^ N - 1) / (B - 1)) : ℤ)
  if k < N then (v + offset) / (B : ℤ) ^ (N - 1 - k) % B - H else 0

variable {N A : ℕ} {z : ℕ → ℤ}

private theorem MirrorGrid.small (h : MirrorGrid N z A) (k : ℕ) (hk : k < N) :
    |squareCoeff z k| < 2 ^ 95 := by
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hb (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : |z i * z (k - i)| ≤ (A : ℤ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (h.bound i ((Finset.mem_range.mp hi).trans_le hk))
      (h.bound _ ((Nat.sub_le k i).trans_lt hk)) (abs_nonneg _) (Int.natCast_nonneg A)
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ hb) ?_
  rw [Finset.card_range, Int.nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right (A ^ 2) hk).trans_lt h.size

private theorem square_lag_digit {v : ℤ} {k : ℕ} (hk : k < N) :
    squareLag N v k = signedDigit (2 * 2 ^ 95) (2 ^ 95) N v (N - 1 - k) := by
  let B : ℕ := 2 ^ 96
  have he : 2 * (2 : ℤ) ^ 95 = (B : ℤ) := by decide
  rw [squareLag, signedDigit, he, signedPack, ← Finset.mul_sum]
  simp only [ite_eq_left hk, ← Nat.geomSum_eq (by decide : 2 ≤ (2 : ℕ) ^ 96),
    Nat.cast_sum, Nat.cast_pow, B]

/-- For symmetric bounded heights, the digit at N-1-k equals the signed
lag numerator. Reversing the second factor converts the convolution into
the autocorrelation, including the zero extension at and beyond N. -/
theorem MirrorGrid.lag (h : MirrorGrid N z A) {v : ℤ}
    (hv : signedPack (2 ^ 96) N z ^ 2 = v) (k : ℕ) :
    squareLag N v k = ∑ i ∈ Finset.range (N - k), z i * z (i + k) := by
  by_cases hk : k < N
  · have ht : N - 1 - k < N :=
      (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos)
    have hw : N - 1 - k + 1 = N - k := by
      rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk)]
    rw [square_lag_digit hk, ← hv, show (2 : ℤ) ^ 96 = 2 * 2 ^ 95 by decide,
      signed_digit_square (by decide) h.small ht, squareCoeff, hw]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.sub_sub (N - 1), Nat.add_comm k i,
      h.mirror (i + k) (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi))]
  · simp only [squareLag, ite_eq_right hk, Nat.sub_eq_zero_of_le (le_of_not_gt hk),
      Finset.range_zero, Finset.sum_empty]

/-- Adjacent signed lag differences supply the integer input to the
shared gamma dot product. -/
def squareDrop (N : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  squareLag N v k - squareLag N v (k + 1)

/-- Lag zero is the energy of the real staircase. A positive integer
value therefore supplies the nonzero-energy hypothesis for the grid. -/
theorem MirrorGrid.energy (h : MirrorGrid N z A) {v : ℤ}
    (hv : signedPack (2 ^ 96) N z ^ 2 = v) :
    (squareLag N v 0 : ℝ) = ∑ i ∈ Finset.range N, (z i : ℝ) ^ 2 := by
  simp only [h.lag hv, Nat.sub_zero, Nat.add_zero, Int.cast_sum, Int.cast_mul, sq]

/-- The decoded lag divided by the energy equals the normalized grid
knot. This formula is shared by the gamma and prime-power comparisons. -/
theorem MirrorGrid.knot (h : MirrorGrid N z A) {v : ℤ}
    (hv : signedPack (2 ^ 96) N z ^ 2 = v) (k : ℕ) :
    gridLag N (fun i ↦ (z i : ℝ)) k = (squareLag N v k : ℝ) / squareLag N v 0 := by
  rw [gridLag, h.energy hv, h.lag hv k]
  simp only [Int.cast_sum, Int.cast_mul]

/-- For a symmetric integer grid, one square, a positive energy W and
a bound D on all drops suffice to use the rational gamma budget. -/
theorem MirrorGrid.gamma (h : MirrorGrid N z A) {v : ℤ} {m W D : ℕ}
    (hv : signedPack (2 ^ 96) N z ^ 2 = v) (hn : N ≤ 2100) (hm : m ≤ N)
    (hw : 0 < W) (he : squareLag N v 0 = W) (hd : ∀ k < N, squareDrop N v k ≤ D) :
    W * compactEvenGamma (gridCorrelation N (1 / 100) (fun i ↦ (z i : ℝ))) ≤
      (gammaBudget N m W D (squareDrop N v) : ℝ) := by
  apply grid_gamma_budget hn hm hw _ _ hd
  · rw [← h.energy hv, he, Int.cast_natCast]
    exact Nat.cast_pos.mpr hw
  · intro k
    rw [gridDrop, h.knot hv, h.knot hv, ← sub_div, he, Int.cast_natCast,
      squareDrop, Int.cast_sub]

end PseudoPrime.PrimeTestBounds.MillerRabin
