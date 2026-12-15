/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.List.OfFn

/-! # Local windows of packed spline convolution coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Pack an interval of shifted samples from the least significant digit. -/
def refinedPackInterval (start len : ℕ) : ℕ :=
  Nat.ofDigits (2 ^ 128)
    (List.ofFn fun i : Fin len ↦ (refinedSplineSample (start + i.val + 1) + 2000000000000000).toNat)

/-- Concatenating two adjacent intervals shifts the second interval by the first length. -/
theorem refined_pack_interval_add (start m n : ℕ) :
    refinedPackInterval start (m + n) =
      refinedPackInterval start m + (2 ^ 128) ^ m * refinedPackInterval (start + m) n := by
  unfold refinedPackInterval
  rw [List.ofFn_add, Nat.ofDigits_append, List.length_ofFn]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

/-- Pack the samples of an interval using a single cubic piece evaluator. -/
def refinedPackCubicPiece (start len piece : ℕ) : ℕ :=
  packNatDigits (2 ^ 128)
    (List.ofFn fun i : Fin len ↦
      (boundaryPieceHeight piece (start + i.val + 1) + 2000000000000000).toNat)

/-- The cubic piece evaluator computes the exact digits on its interval. -/
theorem refined_pack_cubic_piece_eq {start len piece : ℕ} (hEnd : start + len ≤ 66560)
    (hFirst : refinedCubicPieceIndex (start + 1) = piece)
    (hLast : refinedCubicPieceIndex (start + len) = piece) :
    refinedPackCubicPiece start len piece = refinedPackInterval start len := by
  rw [refinedPackCubicPiece, pack_nat_digits_eq, refinedPackInterval]
  apply congrArg (Nat.ofDigits (2 ^ 128))
  apply congrArg List.ofFn
  funext i
  rw [boundary_piece_height_eq (Nat.succ_pos start) hEnd hFirst hLast
      (Nat.succ_le_succ (Nat.le_add_right start i.val)) (Nat.add_le_add_left i.isLt start)]

/-- A certificate for the entire interval supplies the convolution input. -/
theorem refined_binary_input_eq_interval : refinedBinaryInput = refinedPackInterval 0 289279 := by
  rw [refinedBinaryInput, pack_nat_split_eq, refinedPackInterval]
  apply congrArg (Nat.ofDigits (2 ^ 128))
  apply congrArg List.ofFn
  funext i
  rw [refined_spline_cached_sample_eq i.isLt]
  rw [Nat.zero_add]

/-- Take only the requested window of 128-bit coefficients from the convolution square. -/
def refinedDigitWindow (square start len : ℕ) : ℕ :=
  (square >>> (128 * start)) % (2 ^ 128) ^ len

/-- Digits in a window agree with their original indices in the square. -/
theorem refined_digit_window_get (square start len i : ℕ) (hi : i < len) :
    refinedBinaryDigit (refinedDigitWindow square start len) i =
      refinedBinaryDigit square (start + i) := by
  simp only [refinedDigitWindow, refinedBinaryDigit, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [← Nat.add_sub_of_le hi.le, pow_add]
  rw [Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _
      (show (2 ^ 128 : ℕ) ∣ (2 ^ 128) ^ (len - i) from
        dvd_pow_self _ (Nat.ne_of_gt (Nat.sub_pos_of_lt hi)))]
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Restore a signed coefficient from one digit and the two signed prefix values it needs. -/
def refinedRestoreWindowDigit (digit j : ℕ) (loPrefix hiPrefix : ℤ) : ℤ :=
  let lo := j - 289278
  let hi := min j 289278 + 1
  (digit : ℤ) -
    (2 * 2000000000000000 * (hiPrefix - loPrefix) + (hi - lo : ℕ) * (2000000000000000 : ℤ) ^ 2)

/-- The digit window and two prefix values determine the original signed coefficient. -/
theorem refined_window_signed_coeff {square start len i : ℕ}
    (hSquare : square = refinedBinaryInput ^ 2) (hi : i < len) (hj : start + i < 578557) :
    let j := start + i
    let sums := refinedSignedTable 289279
    refinedRestoreWindowDigit (refinedBinaryDigit (refinedDigitWindow square start len) i) j
        (sums[j - 289278]?.getD 0) (sums[min j 289278 + 1]?.getD 0) =
      refinedSplineConvCoeff j := by
  subst square
  dsimp only
  rw [refined_digit_window_get _ _ _ _ hi]
  exact refined_binary_read_eq hj

/-- A block can supply only the square window and prefix values used by this coefficient. -/
theorem refined_window_signed_of_values {start len i bits : ℕ} {loValue hiValue : ℤ} (hi : i < len)
    (hj : start + i < 578557) (hBits : refinedDigitWindow (refinedBinaryInput ^ 2) start len = bits)
    (hLo : (refinedSignedTable 289279)[start + i - 289278]?.getD 0 = loValue)
    (hHi : (refinedSignedTable 289279)[min (start + i) 289278 + 1]?.getD 0 = hiValue) :
    refinedRestoreWindowDigit (refinedBinaryDigit bits i) (start + i) loValue hiValue =
      refinedSplineConvCoeff (start + i) := by
  have h := refined_window_signed_coeff rfl hi hj
  dsimp only at h
  rwa [hBits, hLo, hHi] at h

/-- Read a signed prefix from the packed input by reducing its low digits
modulo the base minus one. -/
def refinedPrefixFromWord (word n : ℕ) : ℤ :=
  (((word % (2 ^ 128) ^ n) % ((2 ^ 128) - 1) : ℕ) : ℤ) - (n : ℤ) * 2000000000000000

/-- The digit-sum residue does not wrap and gives exactly the signed prefix. -/
theorem refined_prefix_from_word_eq {n : ℕ} (hn : n ≤ 289279) :
    refinedPrefixFromWord refinedBinaryInput n = refinedSignedPrefix n := by
  let a (i : ℕ) : ℕ := (refinedSplineSample (i + 1) + 2000000000000000).toNat
  let f (i : Fin 289279) : ℕ := a i.val
  have hInput : refinedBinaryInput = Nat.ofDigits (2 ^ 128) (List.ofFn f) := by
    rw [refined_binary_input_eq_interval, refinedPackInterval]
    apply congrArg (Nat.ofDigits (2 ^ 128))
    apply congrArg List.ofFn
    funext i
    simp only [f, a, Nat.zero_add]
  have hDigit (i : ℕ) (hi : i < 289279) : a i ≤ 4000000000000000 :=
    refined_shifted_sample_le ⟨i, hi⟩
  have hBase : ∀ x ∈ List.ofFn f, x < (2 ^ 128 : ℕ) := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (hDigit i.val i.isLt).trans_lt (by decide)
  have hTake : (List.ofFn f).take n = List.ofFn (fun i : Fin n ↦ a i.val) :=
    (Fin.ofFn_take_eq_take_ofFn hn f).symm
  have hSum : (∑ i ∈ Finset.range n, a i) < (2 ^ 128 : ℕ) - 1 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, (4000000000000000 : ℕ) := by
        exact Finset.sum_le_sum (fun i hi ↦ hDigit i ((Finset.mem_range.mp hi).trans_le hn))
      _ = n * 4000000000000000 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ 289279 * 4000000000000000 := Nat.mul_le_mul_right _ hn
      _ < _ := by decide
  unfold refinedPrefixFromWord
  rw [hInput, Nat.ofDigits_mod_pow_eq_ofDigits_take n (by decide) (List.ofFn f) hBase, hTake,
    Nat.ofDigits_mod, show (2 ^ 128 : ℕ) % ((2 ^ 128) - 1) = 1 by decide, Nat.ofDigits_one,
    List.sum_ofFn, Fin.sum_univ_eq_sum_range, Nat.mod_eq_of_lt hSum]
  unfold refinedSignedPrefix
  rw [Nat.cast_sum]
  have hCast (i : ℕ) : (a i : ℤ) = refinedSplineSample (i + 1) + 2000000000000000 := by
    have h := (abs_le.mp (refined_spline_sample_coarse (i + 1))).1
    exact Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp h)
  simp only [hCast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    add_sub_cancel_right]

/-- The packed input can replace the full prefix table at any valid index. -/
theorem refined_window_prefix_lookup {n : ℕ} (hn : n ≤ 289279) :
    (refinedSignedTable 289279)[n]?.getD 0 = refinedPrefixFromWord refinedBinaryInput n := by
  rw [refined_signed_table_get le_rfl hn, Option.getD_some, refined_prefix_from_word_eq hn]

/-- A digit window and the packed input suffice to recover any signed coefficient in support. -/
theorem refined_signed_window_from_input {start len i bits word : ℕ} (hi : i < len)
    (hj : start + i < 578557) (hBits : refinedDigitWindow (refinedBinaryInput ^ 2) start len = bits)
    (hWord : refinedBinaryInput = word) :
    let j := start + i
    refinedRestoreWindowDigit (refinedBinaryDigit bits i) j
        (refinedPrefixFromWord word (j - 289278)) (refinedPrefixFromWord word (min j 289278 + 1)) =
      refinedSplineConvCoeff j := by
  refine refined_window_signed_of_values hi hj hBits ?_ ?_
  · rw [refined_window_prefix_lookup (Nat.sub_le_iff_le_add.mpr hj.le), hWord]
  · rw [refined_window_prefix_lookup (Nat.succ_le_succ (min_le_right _ _)), hWord]

private theorem refined_input_digit {j : ℕ} (hj : j < 289279) :
    refinedBinaryDigit refinedBinaryInput j =
      (refinedSplineSample (j + 1) + 2000000000000000).toNat := by
  have hin : refinedBinaryInput = Nat.ofDigits (2 ^ 128) (List.ofFn refinedShiftedSample) := by
    rw [refined_binary_input_eq_interval, refinedPackInterval]
    apply congrArg (Nat.ofDigits (2 ^ 128))
    apply congrArg List.ofFn
    funext i
    simp only [refinedShiftedSample, Nat.zero_add]
  have hBase : ∀ x ∈ List.ofFn refinedShiftedSample, x < (2 ^ 128 : ℕ) := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (refined_shifted_sample_le i).trans_lt (by decide)
  have hIndex : j < (List.ofFn refinedShiftedSample).length := by
    simpa only [List.length_ofFn] using hj
  rw [hin, refinedBinaryDigit, Nat.shiftRight_eq_div_pow, pow_mul,
    packed_nat_digit (by decide) _ hBase hIndex, List.getElem_ofFn, refinedShiftedSample]

/-- Starting from a certified prefix, add only digits from the selected input window. -/
def refinedAdvancePrefix (bits : ℕ) (seed : ℤ) : ℕ → ℤ
  | 0 => seed
  | n + 1 => refinedAdvancePrefix bits seed n + (refinedBinaryDigit bits n : ℤ) - 2000000000000000

/-- A window and its starting prefix give every prefix through the end of that window. -/
theorem refined_prefix_advance_eq {start len n bits : ℕ} {seed : ℤ} (hLen : n ≤ len)
    (hEnd : start + n ≤ 289279) (hBits : refinedDigitWindow refinedBinaryInput start len = bits)
    (hSeed : refinedSignedPrefix start = seed) :
    refinedAdvancePrefix bits seed n = refinedSignedPrefix (start + n) := by
  induction n with
  | zero => rw [refinedAdvancePrefix, Nat.add_zero, hSeed]
  | succ n ih =>
    have hn : n < len := hLen
    have hj : start + n < 289279 := hEnd
    have hSample :
      (refinedBinaryDigit bits n : ℤ) = refinedSplineSample (start + n + 1) + 2000000000000000 := by
      rw [← hBits, refined_digit_window_get _ _ _ _ hn, refined_input_digit hj]
      have h := (abs_le.mp (refined_spline_sample_coarse (start + n + 1))).1
      exact Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp h)
    rw [refinedAdvancePrefix, ih hn.le hj.le, hSample, ← Nat.add_assoc, refined_signed_prefix_succ]
    rw [← add_assoc, add_sub_cancel_right]

/-- Local input digits replace any table lookup within the certified interval. -/
theorem refined_prefix_table_advance_eq {start len n bits : ℕ} {seed : ℤ} (hLen : n ≤ len)
    (hEnd : start + n ≤ 289279) (hBits : refinedDigitWindow refinedBinaryInput start len = bits)
    (hSeed : refinedPrefixFromWord refinedBinaryInput start = seed) :
    (refinedSignedTable 289279)[start + n]?.getD 0 = refinedAdvancePrefix bits seed n := by
  rw [refined_signed_table_get le_rfl hEnd, Option.getD_some,
    refined_prefix_advance_eq hLen hEnd hBits]
  rwa [refined_prefix_from_word_eq ((Nat.le_add_right start n).trans hEnd)] at hSeed

end PseudoPrime.PrimeTestBounds.MillerRabin
