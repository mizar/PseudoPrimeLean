/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpTranspose
import all PseudoPrime.Analysis.PackedMesh

/-! # Translating all 22 component fields before the transpose -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Read the j-th 100-bit field of x, starting at the low end. -/
def columnField (x j : ℕ) : ℕ :=
  (x >>> (100 * j)) % 2 ^ 100

/-- A one in each of the n low component fields. This recurrence is
used to prove the correctness of the single constant in the checker. -/
private def fieldOnes : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + fieldOnes n * 2 ^ 100

/-- Removing the lowest field shifts every later index by one. -/
private theorem field_succ (x j : ℕ) : columnField x (j + 1) = columnField (x / 2 ^ 100) j := by
  simp only [columnField, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [Nat.add_comm j, Nat.mul_add, Nat.mul_one, pow_add]

/-- If all n signed differences fit after shifting by a, the entire
subtraction is nonnegative and each field gives its own difference.
No bound is needed on the bits above the final selected field. -/
private theorem fields_sub (a b n x : ℕ)
    (h : ∀ j < n, b ≤ columnField x j + a ∧ columnField x j + a < b + 2 ^ 100) :
    b * fieldOnes n ≤ x + a * fieldOnes n ∧
      ∀ j < n, columnField (x + a * fieldOnes n - b * fieldOnes n) j = columnField x j + a - b := by
  induction n generalizing x with
  | zero =>
    rw [fieldOnes, Nat.mul_zero]
    exact ⟨Nat.zero_le _, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ n
    ih =>
    have hl : b ≤ x % 2 ^ 100 + a ∧ x % 2 ^ 100 + a < b + 2 ^ 100 := by
      simpa only [columnField, Nat.mul_zero, Nat.shiftRight_zero] using h 0 (Nat.succ_pos _)
    obtain ⟨hn, ht⟩ :=
      ih (x / 2 ^ 100)
        (fun i hi ↦ by
          rw [← field_succ]; exact h (i + 1) (Nat.succ_lt_succ hi))
    let u := x % 2 ^ 100 + a - b
    let v := x / 2 ^ 100 + a * fieldOnes n - b * fieldOnes n
    have hu : u < 2 ^ 100 :=
      (Nat.sub_lt_iff_lt_add hl.1).mpr
        (by
          rw [Nat.add_comm (2 ^ 100) b]; exact hl.2)
    have he : x + a * fieldOnes (n + 1) = u + v * 2 ^ 100 + b * fieldOnes (n + 1) := by
      have h1 : u + b = x % 2 ^ 100 + a := Nat.sub_add_cancel hl.1
      have h2 : v + b * fieldOnes n = x / 2 ^ 100 + a * fieldOnes n := Nat.sub_add_cancel hn
      rw [fieldOnes]
      linarith only [h1, h2, Nat.mod_add_div x (2 ^ 100)]
    rw [he, Nat.add_sub_cancel]
    refine ⟨Nat.le_add_left _ _, fun j hj ↦ ?_⟩
    cases j with
    | zero =>
      simp only [columnField, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hu]
      rfl
    | succ
      j =>
      rw [field_succ, field_succ x, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 100),
        Nat.div_eq_of_lt hu, Nat.zero_add]
      exact ht j (Nat.lt_of_succ_lt_succ hj)

/-- The alternating fields coincide with the two parts of the mesh
digit, before subtracting the common translation. -/
private theorem field_pair (t : ColumnTotal) (j : ℕ) :
    t.read j =
      ((columnField t.word (2 * j) : ℤ) - ↑(t.count * columnBias),
        (columnField t.word (2 * j + 1) : ℤ) - ↑(t.count * columnBias)) := by
  have he : Analysis.meshRadix j = 2 ^ (100 * (2 * j)) := by
    rw [Analysis.meshRadix, Nat.shiftLeft_eq, one_mul, ← Nat.mul_assoc]
  have hr : Analysis.meshRadix 1 = 2 ^ 100 * 2 ^ 100 := by decide
  simp only [ColumnTotal.read, Analysis.meshDigit, columnField, Nat.shiftRight_eq_div_pow, he, hr,
    Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ 100) (2 ^ 100)), Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one, pow_add]

/-- Bounds for the 11 complex bin sums before the convolution shift.
They follow from the transform input estimates. -/
def ColumnTotal.fits (t : ColumnTotal) : Prop :=
  ∀ j < 11, |(t.read j).1| ≤ 17 * 2 ^ 80 ∧ |(t.read j).2| ≤ 17 * 2 ^ 80

/-- Every field has room for the new shift, independently of how
many columns contributed to this frequency. -/
private theorem field_room {t : ColumnTotal} (ht : t.fits) (i : ℕ) (hi : i < 22) :
    t.count * columnBias ≤ columnField t.word i + 17 * 2 ^ 80 ∧
      columnField t.word i + 17 * 2 ^ 80 < t.count * columnBias + 2 ^ 100 := by
  have hj : i / 2 < 11 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi
  have hh := ht _ hj
  rw [field_pair] at hh
  have hb : |(columnField t.word i : ℤ) - ↑(t.count * columnBias)| ≤ 17 * 2 ^ 80 := by
    have he := Nat.mod_add_div i 2
    rcases Nat.mod_two_eq_zero_or_one i with ha | ha
    · rw [ha, zero_add] at he
      simpa only [he] using hh.1
    · rw [ha, Nat.add_comm] at he
      simpa only [he] using hh.2
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor
  · apply Int.ofNat_le.mp
    rw [Nat.cast_add, Nat.cast_mul 17, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [hl]
  · apply Int.ofNat_lt.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hu ⊢
    linarith only [hu]

/-- Replace all accumulated 100-bit offsets in one addition and one
subtraction. The same mask has 22 ones spaced 100 bits apart. -/
def ColumnTotal.rebase (t : ColumnTotal) : ℕ :=
  let ones := (2 ^ 2200 - 1) / (2 ^ 100 - 1)
  t.word + 17 * 2 ^ 80 * ones - t.count * columnBias * ones

/-- Reading one translated field returns exactly the shifted signed
value used in each operand of the cyclic convolution. -/
theorem column_rebase_read {t : ColumnTotal} (ht : t.fits) (j : ℕ) (hj : j < 11) :
    columnField t.rebase (2 * j) = ((t.read j).1 + 17 * 2 ^ 80).toNat ∧
      columnField t.rebase (2 * j + 1) = ((t.read j).2 + 17 * 2 ^ 80).toNat := by
  have he : (2 ^ 2200 - 1) / (2 ^ 100 - 1) = fieldOnes 22 := by decide +kernel
  have hu := (fields_sub _ _ 22 _ (field_room ht)).2
  have h1 : 2 * j + 1 < 22 := by linarith only [hj]
  have h0 : 2 * j < 22 := Nat.lt_trans (Nat.lt_succ_self _) h1
  have hv (v b : ℕ) : v + 17 * 2 ^ 80 - b = ((v : ℤ) - b + 17 * 2 ^ 80).toNat := by
    rw [← Int.toNat_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      sub_add_eq_add_sub]
  simp only [ColumnTotal.rebase, he, hu _ h0, hu _ h1, field_pair, hv, and_self]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
