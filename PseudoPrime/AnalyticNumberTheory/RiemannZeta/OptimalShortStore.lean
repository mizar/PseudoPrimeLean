/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortUnsigned

/-! # Storing and reading 128-bit endpoint powers -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Read the field at index `i` in a base-2^128 integer, with field zero reserved. -/
def shortSlot (u i : ℕ) : ℕ :=
  (u >>> (128 * i)) % 2 ^ 128

/-- Store the first `k` encoded powers at indices one through `k` for reuse in products. -/
def shortArchive (f : ℕ → ℤ × ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shortArchive f k + (shortEncode (f (k + 1)) <<< (128 * (k + 1)))

/-- Rewrite the shift as a radix multiplication for the field bounds and lookups. -/
private theorem archive_step (f : ℕ → ℤ × ℤ) (k : ℕ) :
    shortArchive f (k + 1) = shortArchive f k + (2 ^ 128) ^ (k + 1) * shortEncode (f (k + 1)) := by
  rw [shortArchive, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (shortEncode _)]

/-- A digit below the radix extends a bounded lower part by at most one field. -/
private theorem extend_lt {b c x y : ℕ} (hx : x < b) (hy : y < c) : x + b * y < b * c := by
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left b hy)
  rw [Nat.mul_succ, Nat.add_comm x]
  exact Nat.add_lt_add_left hx _

/-- If every power fits, the next field is empty, so insertion needs no masking. -/
theorem short_archive_lt {f : ℕ → ℤ × ℤ} {k : ℕ} (h : ∀ i, 0 < i → i ≤ k → ShortFits 1 (f i)) :
    shortArchive f k < (2 ^ 128) ^ (k + 1) := by
  induction k with
  | zero => exact Nat.pow_pos (by decide)
  | succ k ih =>
    rw [archive_step, pow_succ _ (k + 1)]
    exact
      extend_lt (ih fun i hi hu => h i hi (Nat.le_succ_of_le hu))
        (short_encode_lt (h _ (Nat.succ_pos k) le_rfl))

/-- Inserting a higher field leaves a lower digit unchanged by radix divisibility. -/
private theorem lower_digit {b i k : ℕ} (hb : 0 < b) (hi : i < k) (u v : ℕ) :
    (u + b ^ k * v) / b ^ i % b = u / b ^ i % b := by
  obtain ⟨w, hw⟩ := Nat.pow_dvd_pow b hi
  rw [hw, pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.add_mul_mod_self_left]

/-- Read any stored power exactly. The size bound excludes carry into the newest field. -/
theorem short_slot_eq {f : ℕ → ℤ × ℤ} {i k : ℕ} (h : ∀ j, 0 < j → j ≤ k → ShortFits 1 (f j))
    (hi : 0 < i) (hu : i ≤ k) : shortSlot (shortArchive f k) i = shortEncode (f i) := by
  rw [shortSlot, Nat.shiftRight_eq_div_pow, pow_mul]
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hi hu))
  | succ k ih =>
    have hp := fun j hj hjk => h j hj (Nat.le_succ_of_le hjk)
    rw [archive_step]
    rcases Nat.eq_or_lt_of_le hu with he | hl
    · subst i
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (short_archive_lt hp), Nat.zero_add,
        Nat.mod_eq_of_lt (short_encode_lt (h _ hi hu))]
    · rw [lower_digit (by decide) hl]
      exact ih hp (Nat.le_of_lt_succ hl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
