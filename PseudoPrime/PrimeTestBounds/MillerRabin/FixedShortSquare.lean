/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Low coefficients of an integer square with signed digits -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate the polynomial with n signed coefficients z at the radix B.
This encodes the height vector before squaring. -/
def signedPack (B : ℤ) (n : ℕ) (z : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, z i * B ^ i

/-- Coefficient of degree k in the square of a series with coefficients z.
Only indices from zero to k are needed. -/
def squareCoeff (z : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), z i * z (k - i)

private theorem signed_pack_triangle (B : ℤ) (n : ℕ) (z : ℕ → ℤ) :
    signedPack B n (squareCoeff z) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), z i * B ^ i * (z j * B ^ j) := by
  rw [← Finset.sum_range_diag_flip n (fun i j ↦ z i * B ^ i * (z j * B ^ j))]
  unfold signedPack squareCoeff
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have he : B ^ i * B ^ (k - i) = B ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [← he]
  ring

/-- The first n coefficients of the formal square determine the packed
square modulo B^n. Every omitted product has degree at least n. -/
theorem signed_pack_square (B : ℤ) (n : ℕ) (z : ℕ → ℤ) :
    signedPack B n (squareCoeff z) ≡ signedPack B n z ^ 2 [ZMOD B ^ n] := by
  rw [Int.modEq_iff_dvd, signed_pack_triangle, sq, signedPack, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← Finset.sum_range_add_sum_Ico (fun j ↦ z i * B ^ i * (z j * B ^ j)) (Nat.sub_le n i),
    add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  have h : n ≤ i + j := by
    rw [Nat.add_comm]
    exact Nat.sub_le_iff_le_add.mp (Finset.mem_Ico.mp hj).1
  rw [show z i * B ^ i * (z j * B ^ j) = z i * z j * B ^ (i + j) by
      rw [pow_add]; ring]
  exact dvd_mul_of_dvd_right (pow_dvd_pow B h) _

private theorem signed_pack_succ (B : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    signedPack B (n + 1) f = f 0 + B * signedPack B n (fun i ↦ f (i + 1)) := by
  rw [signedPack, Finset.sum_range_succ', pow_zero, mul_one, add_comm, signedPack, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private theorem signed_pack_digit {B : ℤ} (hb : 0 < B) {n k : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < B) (hk : k < n) (t : ℤ) :
    (signedPack B n f + B ^ n * t) / B ^ k % B = f k := by
  induction n generalizing k f with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    obtain ⟨hl, hu⟩ := hf 0 (Nat.succ_pos _)
    rw [signed_pack_succ, pow_succ' B n, mul_assoc, add_assoc, ← mul_add]
    cases k with
    | zero => rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl hu]
    | succ
      k =>
      rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt hl hu, zero_add]
      exact ih (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hk)

/-- Offset each of the low n digits by H before division, so a negative
coefficient does not borrow from the next digit. Subtract H after reading. -/
def signedDigit (B H : ℤ) (n : ℕ) (v : ℤ) (k : ℕ) : ℤ :=
  (v + signedPack B n (fun _ ↦ H)) / B ^ k % B - H

/-- For B = 2H and coefficients of magnitude below H the low digits of
the packed square recover the signed convolution, regardless of higher terms. -/
theorem signed_digit_square {H : ℤ} (hh : 0 < H) {n k : ℕ} {z : ℕ → ℤ}
    (hc : ∀ i < n, |squareCoeff z i| < H) (hk : k < n) :
    signedDigit (2 * H) H n (signedPack (2 * H) n z ^ 2) k = squareCoeff z k := by
  let B := 2 * H
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (signed_pack_square B n z)
  have hv :
    signedPack B n z ^ 2 + signedPack B n (fun _ ↦ H) =
      signedPack B n (fun i ↦ squareCoeff z i + H) + B ^ n * t := by
    rw [← ht]
    simp only [signedPack, add_mul, Finset.sum_add_distrib]
    ring
  have hf (i : ℕ) (hi : i < n) : 0 ≤ squareCoeff z i + H ∧ squareCoeff z i + H < B := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (hc i hi)
    dsimp only [B]
    constructor <;> linarith only [hl, hu]
  unfold signedDigit
  rw [hv,
    signed_pack_digit
      (by
        dsimp only [B]; linarith only [hh])
      hf hk,
    add_sub_cancel_right]

end PseudoPrime.PrimeTestBounds.MillerRabin
