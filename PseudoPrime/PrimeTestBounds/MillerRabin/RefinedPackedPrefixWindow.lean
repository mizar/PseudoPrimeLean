/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds

/-! # Read convolution windows from the required input prefix -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Digits beyond the right edge of a window do not affect its value. -/
theorem refined_digit_window_mod (word start len : ℕ) :
    refinedDigitWindow (word % (2 ^ 128) ^ (start + len)) start len =
      refinedDigitWindow word start len := by
  simp only [refinedDigitWindow, Nat.shiftRight_eq_div_pow, pow_mul]
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- A remainder modulo `(2 ^ 128) ^ n` determines each digit window ending at
or before digit `n`. This lets several convolution checks share one input prefix. -/
theorem refined_digit_window_of_residue {word low start len n : ℕ} (h : word % (2 ^ 128) ^ n = low)
    (hn : start + len ≤ n) :
    refinedDigitWindow word start len = refinedDigitWindow low start len := by
  rw [← h, ← refined_digit_window_mod word start len, ←
    refined_digit_window_mod (word % (2 ^ 128) ^ n) start len,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hn)]

/-- A packed spline interval fits into the number of digits it contains. -/
private theorem refined_pack_interval_lt (start len : ℕ) :
    refinedPackInterval start len < (2 ^ 128) ^ len := by
  let f (i : Fin len) := (refinedSplineSample (start + i.val + 1) + 2000000000000000).toNat
  have hDigits : ∀ v ∈ List.ofFn f, v < (2 ^ 128 : ℕ) := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    have h := (abs_le.mp (refined_spline_sample_coarse (start + i.val + 1))).2
    have hf : f i ≤ 4000000000000000 := by
      unfold f
      exact Int.toNat_le.mpr (Int.add_le_add_right h 2000000000000000)
    exact hf.trans_lt (by decide)
  have h := Nat.ofDigits_lt_base_pow_length (by decide) hDigits
  simpa only [refinedPackInterval, f, List.length_ofFn] using h

/-- The lowest input digits are exactly the formal packed sample prefix. -/
theorem refined_input_low_digits {n : ℕ} (hn : n ≤ 289279) :
    refinedBinaryInput % (2 ^ 128) ^ n = refinedPackInterval 0 n := by
  have h := refined_pack_interval_add 0 n (289279 - n)
  rw [Nat.add_sub_of_le hn, Nat.zero_add] at h
  rw [refined_binary_input_eq_interval, h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (refined_pack_interval_lt 0 n)

/-- Recover the signed sum of the first `n` samples from their packed interval
by taking the digit-sum residue and subtracting the offset of each digit.
Curvature certificates use this equality to verify their initial prefix sums. -/
theorem refined_prefix_from_interval {n : ℕ} (hn : n ≤ 289279) :
    refinedPrefixFromWord refinedBinaryInput n =
      ((refinedPackInterval 0 n % ((2 ^ 128) - 1) : ℕ) : ℤ) - (n : ℤ) * 2000000000000000 := by
  unfold refinedPrefixFromWord
  rw [refined_input_low_digits hn]

/-- A packed remainder through digit `n` gives every signed sample sum
ending at or before that digit. Local certificates use it for the prefix seeds. -/
theorem refined_prefix_of_residue {word low k n : ℕ} (h : word % (2 ^ 128) ^ n = low) (hk : k ≤ n) :
    refinedPrefixFromWord word k = refinedPrefixFromWord low k := by
  unfold refinedPrefixFromWord
  rw [← h, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)]

/-- A window of the input can use only the sample prefix ending at its right edge. -/
theorem refined_input_window_of_prefix {start len : ℕ} (h : start + len ≤ 289279) :
    refinedDigitWindow refinedBinaryInput start len =
      refinedDigitWindow (refinedPackInterval 0 (start + len)) start len :=
  (refined_digit_window_mod _ _ _).symm.trans
    (congrArg (fun word ↦ refinedDigitWindow word start len) (refined_input_low_digits h))

/-- The local certified packing gives exactly the requested input digits.
The high digits outside the block do not occur in the evaluator. -/
theorem refined_input_window_eq_interval {start len : ℕ} (hend : start + len ≤ 289279) :
    refinedDigitWindow refinedBinaryInput start len = refinedPackInterval start len := by
  rw [refined_input_window_of_prefix hend, refined_pack_interval_add, refinedDigitWindow,
    Nat.shiftRight_eq_div_pow, pow_mul,
    Nat.add_mul_div_left _ _ (pow_pos (by decide : (0 : ℕ) < 2 ^ 128) _),
    Nat.div_eq_of_lt (refined_pack_interval_lt 0 start), zero_add, Nat.zero_add,
    Nat.mod_eq_of_lt (refined_pack_interval_lt start len)]

/-- An input remainder modulo `(2 ^ 128) ^ n` gives the same square digits
as the full input for every window ending at or before digit `n`.
Curvature certificates use this to verify a window with a shared packed prefix. -/
theorem refined_square_window_of_residue {word low start len n : ℕ} (h : word % (2 ^ 128) ^ n = low)
    (hn : start + len ≤ n) :
    refinedDigitWindow (word ^ 2) start len = refinedDigitWindow (low ^ 2) start len := by
  let B := (2 ^ 128) ^ n
  have hm := (Nat.pow_mod word 2 B).trans (congrArg (fun x : ℕ ↦ x ^ 2 % B) h)
  have hl := refined_digit_window_of_residue (word := low ^ 2) rfl hn
  exact (refined_digit_window_of_residue hm hn).trans hl.symm

/-- A square window depends only on the input prefix ending at its right edge. -/
theorem refined_square_window_of_prefix {start len : ℕ} (h : start + len ≤ 289279) :
    refinedDigitWindow (refinedBinaryInput ^ 2) start len =
      refinedDigitWindow ((refinedPackInterval 0 (start + len)) ^ 2) start len :=
  refined_square_window_of_residue (refined_input_low_digits h) le_rfl

/-- Read one signed coefficient before the end of a packed input prefix. Its lower
prefix sum is zero and its upper prefix sum is decoded from the same word. -/
def refinedPrefixRead (word j : ℕ) : ℤ :=
  refinedRestoreWindowDigit (refinedBinaryDigit (word ^ 2) j) j 0
    (refinedPrefixFromWord word (j + 1))

/-- Below the end of a certified packed prefix, both the square digit and the offset
correction agree with the corresponding terms of the full convolution. -/
theorem refined_prefix_read_of_residue {word n j : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (hj : j < n) (hn : n ≤ 289279) :
    refinedPrefixRead word j = refinedSplineConvCoeff j := by
  have hj₁ : j + 1 ≤ 289279 := (Nat.succ_le_of_lt hj).trans hn
  have hj' : j ≤ 289278 := Nat.le_of_lt_succ (hj.trans_le hn)
  have hbits :=
    refined_square_window_of_residue (start := j) (len := 1) hword (Nat.succ_le_of_lt hj)
  have hlo : (refinedSignedTable 289279)[j - 289278]?.getD 0 = 0 := by
    rw [Nat.sub_eq_zero_of_le hj', refined_signed_table_get le_rfl (Nat.zero_le _),
      Option.getD_some, refinedSignedPrefix, Finset.sum_range_zero]
  have hhi :
    (refinedSignedTable 289279)[min j 289278 + 1]?.getD 0 = refinedPrefixFromWord word (j + 1) := by
    rw [min_eq_left hj', refined_signed_table_get le_rfl hj₁, Option.getD_some, ←
      refined_prefix_from_word_eq hj₁, refined_prefix_of_residue hword (Nat.succ_le_of_lt hj)]
  have hj'' : j + 0 < 578557 := by
    rw [Nat.add_zero]
    exact hj.trans_le (hn.trans (by decide : 289279 ≤ 578557))
  have h :=
    refined_window_signed_of_values (i := 0) (by decide : 0 < 1) hj'' hbits
      (by simpa only [Nat.add_zero] using hlo) (by simpa only [Nat.add_zero] using hhi)
  simpa only [Nat.add_zero, refined_digit_window_get _ _ _ _ (by decide : 0 < 1),
    refinedPrefixRead] using h

/-- Compute the four Bernstein controls of an interior cell using the four relevant
coefficients of the packed input prefix. -/
def refinedControlsFromPrefix (word j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let a := refinedPrefixRead word (j - 3)
  let b := refinedPrefixRead word (j - 2)
  let c := refinedPrefixRead word (j - 1)
  let d := refinedPrefixRead word j
  (a + 4 * b + c, 4 * b + 2 * c, 2 * b + 4 * c, b + 4 * c + d)

/-- If the packed prefix covers cell `j` and its three predecessors, the controls
computed from those four coefficients agree with the formal spline controls. -/
theorem refined_prefix_controls_of_residue {word n j : ℕ}
    (hword : refinedBinaryInput % (2 ^ 128) ^ n = word) (h₃ : 3 ≤ j) (hj : j < n)
    (hn : n ≤ 289279) : refinedControlsFromPrefix word j = refinedSplineControls j := by
  have h (k : ℕ) (hk : k ≤ j) := refined_prefix_read_of_residue hword (hk.trans_lt hj) hn
  have h₀ : ¬j < 3 := not_lt.mpr h₃
  have h₁ : ¬j + 1 < 3 := not_lt.mpr (h₃.trans (Nat.le_add_right _ _))
  have h₂ : ¬j + 2 < 3 := not_lt.mpr (h₃.trans (Nat.le_add_right _ _))
  have h₃' : ¬j + 3 < 3 := not_lt.mpr (h₃.trans (Nat.le_add_right _ _))
  rw [refined_spline_controls_eq]
  simp only [refinedControlsFromPrefix, h₀, h₁, h₂, h₃', ite_false, Nat.add_sub_cancel]
  have he₁ : j + 1 - 3 = j - 2 := Nat.add_sub_add_right j 1 2
  have he₂ : j + 2 - 3 = j - 1 := Nat.add_sub_add_right j 2 1
  rw [he₁, he₂, h _ (Nat.sub_le _ _), h _ (Nat.sub_le _ _), h _ (Nat.sub_le _ _), h _ le_rfl]

end PseudoPrime.PrimeTestBounds.MillerRabin
