/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-! # Bounded digit arithmetic for the executable spline convolutions -/

-- Runtime storage stays private to the two fixed grids.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Encode a finite sample prefix by Horner evaluation in ascending digit
order. The fold avoids computing a separate power of the base for each digit. -/
private def packSplineDigits (B n : ℕ) (d : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i acc ↦ d i + B * acc) 0

/-- The Horner encoding equals the finite sum of digits times base powers. -/
private theorem pack_spline_digits_eq (B n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B n d = ∑ i ∈ Finset.range n, d i * B ^ i := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [packSplineDigits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    change d 0 + B * packSplineDigits B n (fun i ↦ d (i + 1)) = _
    rw [ih, Finset.sum_range_succ', pow_zero, mul_one, add_comm (d 0), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl

/-- Concatenate two little-endian sample blocks, shifting only the block
with larger indices. This lets checked packed blocks be combined arithmetically. -/
private theorem pack_spline_digits_append (B m n : ℕ) (d : ℕ → ℕ) :
    packSplineDigits B (m + n) d =
      packSplineDigits B m d + B ^ m * packSplineDigits B n (fun j ↦ d (m + j)) := by
  simp only [pack_spline_digits_eq]
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ac_rfl

/-- Pack a run of full pages followed by a short page, starting at `start`.
Each entry encodes at most `step` digits when `last ≤ step`. The offset passed
to the next call avoids nested functions for the digit indices. -/
private def splinePages (B step last : ℕ) (d : ℕ → ℕ) : ℕ → ℕ → List ℤ
  | 0, start => [packSplineDigits B last (fun i ↦ d (start + i))]
  | n + 1, start =>
    (packSplineDigits B step (fun i ↦ d (start + i)) : ℤ) ::
      splinePages B step last d n (start + step)

/-- Even an empty partial page leaves one zero entry. This length determines
the range of readable columns after the square. -/
private theorem spline_pages_length (B step last : ℕ) (d : ℕ → ℕ) (n start : ℕ) :
    (splinePages B step last d n start).length = n + 1 := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => rw [splinePages, List.length_cons, ih]

/-- The page list represents the original digit sum for any starting index.
The proof splits the sum after one full page at a time. -/
private theorem spline_pages_eval (B step last : ℕ) (d : ℕ → ℕ) (n start : ℕ) :
    blockEval (B ^ step : ℕ) (splinePages B step last d n start) =
      (packSplineDigits B (step * n + last) (fun i ↦ d (start + i)) : ℤ) := by
  induction n generalizing start with
  | zero => rw [splinePages, blockEval, blockEval, mul_zero, add_zero, Nat.mul_zero, Nat.zero_add]
  | succ n
    ih =>
    rw [splinePages, blockEval, ih, Nat.mul_succ, Nat.add_comm (step * n) step, Nat.add_assoc step,
      pack_spline_digits_append B step, Nat.cast_add, Nat.cast_mul]
    simp only [Nat.add_assoc]

/-- Every row added to the partial square retains at least its old length. -/
private theorem block_acc_length (d : ℤ) (xs ys : List ℤ) :
    ys.length ≤ (blockAcc d xs ys).length := by
  induction xs generalizing ys with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys => exact Nat.succ_le_succ (ih ys)

/-- The square has a column for every pair of input positions, with one
extra entry so that a carry out of the top product is available. -/
private theorem square_columns (xs : List ℤ) : 2 * xs.length ≤ (blockSquare xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ, blockSquare, List.length_cons]
    exact
      Nat.succ_le_succ
        ((Nat.succ_le_succ ih).trans (block_acc_length (2 * x) xs (0 :: blockSquare xs)))

/-- Normalize signed columns in increasing order. Add the incoming carry
before reducing modulo `q`. Only columns requested by the decoder are used. -/
private def normalizePages (q : ℤ) : ℤ → List ℤ → List ℕ
  | _, [] => []
  | c, x :: xs => ((x + c) % q).toNat :: normalizePages q ((x + c) / q) xs

/-- For positive `q`, every available entry is the corresponding digit of
the exact signed value plus the initial carry. The division identity works
also with negative numerators and carries. -/
private theorem normalized_page_eq {q : ℤ} (hq : 0 < q) (xs : List ℤ) (c : ℤ) {i : ℕ}
    (hi : i < xs.length) :
    (((normalizePages q c xs)[i]?.getD 0 : ℕ) : ℤ) = (blockEval q xs + c) / q ^ i % q := by
  induction xs generalizing c i with
  | nil => exact False.elim ((Nat.not_lt_zero i) hi)
  | cons x xs ih =>
    rw [normalizePages, blockEval, add_right_comm x]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.getD_some, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne'),
        pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
    | succ i =>
      rw [List.getElem?_cons_succ, ih _ (Nat.lt_of_succ_lt_succ hi), pow_succ', ←
        Int.ediv_ediv_of_nonneg hq.le, Int.add_mul_ediv_left _ _ hq.ne', add_comm]

/-- Store the convolution in base `B^step`. The digit source supplies
`step * n + last` samples. This array is shared by all coefficient queries. -/
private def splineSquarePages (B step n last : ℕ) (d : ℕ → ℕ) : Array ℕ :=
  (normalizePages (B ^ step : ℕ) 0 (blockSquare (splinePages B step last d n 0))).toArray

/-- Recover one whole page of a square by indexing the normalized columns.
The full natural number on the right is used only in the equality proof. -/
private theorem square_page_eq {B : ℕ} (hB : 0 < B) (step n last : ℕ) (d : ℕ → ℕ) {i : ℕ}
    (hi : i < 2 * (n + 1)) :
    (splineSquarePages B step n last d)[i]?.getD 0 =
      packSplineDigits B (step * n + last) d ^ 2 / (B ^ step) ^ i % (B ^ step) := by
  rw [splineSquarePages, List.getElem?_toArray]
  let xs := splinePages B step last d n 0
  have hx : i < (blockSquare xs).length := by
    apply lt_of_lt_of_le _ (square_columns xs)
    rw [show xs.length = n + 1 from spline_pages_length B step last d n 0]
    exact hi
  apply (Nat.cast_injective (R := ℤ))
  have hq : (0 : ℤ) < ↑(B ^ step) := Int.natCast_pos.mpr (Nat.pow_pos hB)
  rw [normalized_page_eq hq _ _ hx, eval_block_square, spline_pages_eval, add_zero,
    Int.natCast_emod, Int.natCast_ediv]
  simp only [Nat.zero_add, Nat.cast_pow]

/-- Extract one base-`B` digit from a stored page with quotient and remainder.
Queries beyond the end of the array read zero. -/
private def splinePageDigit (B step : ℕ) (pages : Array ℕ) (i : ℕ) : ℕ :=
  pages[i / step]?.getD 0 / B ^ (i % step) % B

/-- Reducing a quotient modulo one page preserves each of its interior digits.
The argument uses the divisibility of two powers of the same base. -/
private theorem digit_in_page (B w start step j : ℕ) (hj : j < step) :
    w / B ^ start % B ^ step / B ^ j % B = w / B ^ (start + j) % B := by
  rw [← Nat.add_sub_of_le hj.le, pow_add, Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self B (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)))]
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- For an in-range index, the two-stage lookup returns exactly the digit
of the mathematical square. The quotient and remainder split the index. -/
private theorem square_page_digit_eq {B step n last i : ℕ} (d : ℕ → ℕ) (hB : 0 < B) (hs : 0 < step)
    (hi : i < 2 * (n + 1) * step) :
    splinePageDigit B step (splineSquarePages B step n last d) i =
      packSplineDigits B (step * n + last) d ^ 2 / B ^ i % B := by
  rw [splinePageDigit, square_page_eq hB _ _ _ _ ((Nat.div_lt_iff_lt_mul hs).mpr hi), ← pow_mul,
    digit_in_page _ _ _ _ _ (Nat.mod_lt _ hs), Nat.div_add_mod]

/-- Read a digit from the square of the first m digits, splitting the input
at every `step` digits. The closure shares its pages among all queries.
An index beyond twice the length has zero digit, even for an empty input. -/
private def squareReader (B m step : ℕ) (d : ℕ → ℕ) : ℕ → ℕ :=
  let pages := splineSquarePages B step (m / step) (m % step) d
  fun k ↦ if k < 2 * m then splinePageDigit B step pages k else 0

/-- No digit sum over m positions reaches the next base power when every
input digit is below the positive base. Split off the highest position. -/
private theorem digit_sum_lt {B : ℕ} (d : ℕ → ℕ) (hd : ∀ i, d i < B) (m : ℕ) :
    ∑ i ∈ Finset.range m, d i * B ^ i < B ^ m := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero]
    exact Nat.zero_lt_one
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    apply lt_of_lt_of_le (Nat.add_lt_add_right ih (d m * B ^ m))
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hd m)

/-- For any requested index, the page reader returns the same digit as
the formal square for every positive page length. Beyond the computed
pages use the digit sum bound. -/
private theorem square_reader_eq {B step : ℕ} (hB : 0 < B) (hs : 0 < step) (d : ℕ → ℕ)
    (hd : ∀ i, d i < B) (m k : ℕ) :
    squareReader B m step d k = (∑ i ∈ Finset.range m, d i * B ^ i) ^ 2 / B ^ k % B := by
  dsimp only [squareReader]
  by_cases hk : k < 2 * m
  · have hm : m < (m / step + 1) * step := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
    have hi : k < 2 * (m / step + 1) * step := by
      rw [Nat.mul_assoc]
      exact hk.trans_le (Nat.mul_le_mul_left 2 hm.le)
    rw [ite_eq_left hk, square_page_digit_eq d hB hs hi, Nat.div_add_mod, pack_spline_digits_eq]
  · have hb : (B ^ m) ^ 2 ≤ B ^ k := by
      rw [← pow_mul, Nat.mul_comm m]
      exact Nat.pow_le_pow_right hB (Nat.le_of_not_gt hk)
    have ht := Nat.pow_lt_pow_left (digit_sum_lt d hd m) (by decide : 2 ≠ 0)
    rw [ite_eq_right hk, Nat.div_eq_of_lt (ht.trans_le hb), Nat.zero_mod]

end PseudoPrime.PrimeTestBounds.MillerRabin
