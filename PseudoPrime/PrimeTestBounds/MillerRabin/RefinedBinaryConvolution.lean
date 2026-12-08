/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise

/-! # Binary extraction of signed spline convolution coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Prefix sum of the signed interior samples, with the first interior
sample at index zero. -/
def refinedSignedPrefix (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, refinedSplineSample (i + 1)

/-- The signed prefix can be tabulated by adding one sample per entry. -/
theorem refined_signed_prefix_succ (n : ℕ) :
    refinedSignedPrefix (n + 1) = refinedSignedPrefix n + refinedSplineSample (n + 1) :=
  Finset.sum_range_succ _ _

/-- Reversing the summation indices leaves the signed sample sum
in a convolution coefficient window unchanged. -/
theorem refined_conv_window_reflect (j : ℕ) :
    (∑ i ∈ Finset.Icc (j - 289278) (min j 289278), refinedSplineSample (j - i + 1)) =
      ∑ i ∈ Finset.Icc (j - 289278) (min j 289278), refinedSplineSample (i + 1) := by
  let s := Finset.Icc (j - 289278) (min j 289278)
  have hmem (i : ℕ) (hi : i ∈ s) : j - i ∈ s := by
    change i ∈ Finset.Icc _ _ at hi
    change j - i ∈ Finset.Icc _ _
    rw [Finset.mem_Icc, le_min_iff] at hi ⊢
    omega
  have hinv (i : ℕ) (hi : i ∈ s) : j - (j - i) = i := by
    exact Nat.sub_sub_self ((Finset.mem_Icc.mp hi).2.trans (min_le_left _ _))
  exact Finset.sum_bij' (fun i _ ↦ j - i) (fun i _ ↦ j - i) hmem hmem hinv hinv (fun _ _ ↦ rfl)

/-- Two prefix lookups give the signed offset correction for one digit. -/
theorem refined_pack_correction_prefix {j : ℕ} (hj : j < 578557) :
    refinedPackCorrection j =
      2 * 2000000000000000 *
          (refinedSignedPrefix (min j 289278 + 1) - refinedSignedPrefix (j - 289278)) +
        (min j 289278 + 1 - (j - 289278) : ℕ) * (2000000000000000 : ℤ) ^ 2 := by
  have hlo : j - 289278 ≤ min j 289278 + 1 := by omega
  have hwindow :
    (∑ i ∈ Finset.Icc (j - 289278) (min j 289278), refinedSplineSample (i + 1)) =
      refinedSignedPrefix (min j 289278 + 1) - refinedSignedPrefix (j - 289278) := by
    unfold refinedSignedPrefix
    rw [← Finset.sum_Ico_eq_sub _ hlo]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    · intro i _
      rfl
  unfold refinedPackCorrection
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, refined_conv_window_reflect,
    hwindow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  ring

private def pushSignedPrefix (xs : Array ℤ) (i : ℕ) : Array ℤ :=
  xs.push ((xs[i]?.getD 0) + refinedSplineCachedSample i)

/-- Build a table containing the zero prefix followed by the accumulated
signed samples. Each entry uses one cached sample and the prior prefix. -/
def refinedSignedTable (n : ℕ) : Array ℤ :=
  (List.range n).foldl pushSignedPrefix #[0]

private theorem signed_table_step (n : ℕ) :
    refinedSignedTable (n + 1) = pushSignedPrefix (refinedSignedTable n) n := by
  rw [refinedSignedTable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem signed_table_size (n : ℕ) : (refinedSignedTable n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [signed_table_step, pushSignedPrefix, Array.size_push, ih]

/-- All valid entries of the table agree with the mathematical prefix sums. -/
theorem refined_signed_table_get {n i : ℕ} (hn : n ≤ 289279) (hi : i ≤ n) :
    (refinedSignedTable n)[i]? = some (refinedSignedPrefix i) := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp only [refinedSignedPrefix, Finset.sum_range_zero]; rfl
  | succ n ih =>
    have hn' : n ≤ 289279 := (Nat.le_succ _).trans hn
    rw [signed_table_step, pushSignedPrefix, Array.getElem?_push, signed_table_size]
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [ite_eq_right hlt.ne, ih hn' (Nat.le_of_lt_succ hlt)]
    · rw [ite_eq_left rfl, ih hn' le_rfl, Option.getD_some,
        refined_spline_cached_sample_eq (Nat.lt_of_succ_le hn), refined_signed_prefix_succ]

/-- Pack the least significant digits first in the input, with a
tail-recursive traversal from the most significant digit. -/
def packNatDigits (b : ℕ) (xs : List ℕ) : ℕ :=
  xs.reverse.foldl (fun acc d ↦ d + b * acc) 0

/-- The tail-recursive pack has the same value as the positional definition. -/
theorem pack_nat_digits_eq (b : ℕ) (xs : List ℕ) : packNatDigits b xs = Nat.ofDigits b xs := by
  induction xs with
  | nil => rfl
  | cons d xs
    ih =>
    rw [packNatDigits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.ofDigits_cons]
    exact congrArg (fun x ↦ d + b * x) ih

/-- Pack digits by splitting the list into two halves at each level.
Leaf chunks use the tail-recursive packer. -/
def packNatSplit (b : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => packNatDigits b xs
  | depth + 1, xs =>
    let h := xs.length / 2
    packNatSplit b depth (xs.take h) + b ^ h * packNatSplit b depth (xs.drop h)

/-- Splitting the input preserves the exact integer that it represents. -/
theorem pack_nat_split_eq (b d : ℕ) (xs : List ℕ) : packNatSplit b d xs = Nat.ofDigits b xs := by
  induction d generalizing xs with
  | zero => exact pack_nat_digits_eq b xs
  | succ d ih =>
    let h := xs.length / 2
    change packNatSplit b d (xs.take h) + b ^ h * packNatSplit b d (xs.drop h) = _
    rw [ih, ih]
    have hl : (xs.take h).length = h := by rw [List.length_take, min_eq_left (Nat.div_le_self _ _)]
    have hpack := Nat.ofDigits_append (b := b) (l1 := xs.take h) (l2 := xs.drop h)
    rw [List.take_append_drop, hl] at hpack
    exact hpack.symm

/-- A power-of-two base allows extraction using a single right shift
and a remainder by the fixed base. -/
def refinedBinaryDigit (square j : ℕ) : ℕ :=
  (square >>> (128 * j)) % (2 ^ 128)

private theorem refined_binary_digit_eq (square j : ℕ) :
    refinedBinaryDigit square j = square / (2 ^ 128) ^ j % (2 ^ 128) := by
  rw [refinedBinaryDigit, Nat.shiftRight_eq_div_pow, pow_mul]

/-- The 128-bit base is large enough to hold each shifted convolution
coefficient without carry. -/
theorem refined_binary_pack_square {j : ℕ} (hj : j < 578557) :
    refinedBinaryDigit ((Nat.ofDigits (2 ^ 128) (List.ofFn refinedShiftedSample)) ^ 2) j =
      (Polynomial.ofFn 289279 refinedShiftedSample ^ 2).coeff j := by
  let p := Polynomial.ofFn 289279 refinedShiftedSample
  have hd : (p * p).natDegree < 578557 := by
    have hp : p.natDegree < 289279 := Polynomial.ofFn_natDegree_lt (by decide) _
    have h := Polynomial.natDegree_mul_le (p := p) (q := p)
    omega
  have hc (i : ℕ) (hi : i < 578557) : (p * p).coeff i < 2 ^ 128 := by
    have h :=
      packed_mul_coeff_le refinedShiftedSample refinedShiftedSample refined_shifted_sample_le
        refined_shifted_sample_le i
    have hh :=
      Nat.mul_le_mul_right (4000000000000000 * 4000000000000000) (show i + 1 ≤ 578557 by omega)
    exact h.trans_lt (hh.trans_lt (by decide))
  rw [refined_binary_digit_eq, pow_two, pow_two, packed_ofFn_eval]
  exact packed_poly_mul_coeff (by decide) p p hd hc hj

/-- Split and pack the shifted samples in a binary base. -/
def refinedBinaryInput : ℕ :=
  packNatSplit (2 ^ 128) 12
    (List.ofFn fun i : Fin 289279 ↦ (refinedSplineCachedSample i.val + 2000000000000000).toNat)

private theorem refined_binary_input_eq :
    refinedBinaryInput = Nat.ofDigits (2 ^ 128) (List.ofFn refinedShiftedSample) := by
  rw [refinedBinaryInput, pack_nat_split_eq]
  apply congrArg (Nat.ofDigits (2 ^ 128))
  apply congrArg List.ofFn
  funext i
  rw [refined_spline_cached_sample_eq i.isLt, refinedShiftedSample]

/-- Restore one signed coefficient using the binary digit and two prefix
lookups. The square and the prefix table are explicit reusable inputs. -/
def refinedBinaryRead (square : ℕ) (entries : Array ℤ) (j : ℕ) : ℤ :=
  let lo := j - 289278
  let hi := min j 289278 + 1
  (refinedBinaryDigit square j : ℤ) -
    (2 * 2000000000000000 * ((entries[hi]?.getD 0) - (entries[lo]?.getD 0)) +
      (hi - lo : ℕ) * (2000000000000000 : ℤ) ^ 2)

/-- Every coefficient restored from the binary square equals the original
signed spline convolution coefficient. -/
theorem refined_binary_read_eq {j : ℕ} (hj : j < 578557) :
    refinedBinaryRead (refinedBinaryInput ^ 2) (refinedSignedTable 289279) j =
      refinedSplineConvCoeff j := by
  rw [refined_conv_eq_packed hj, refined_pack_correction_prefix hj]
  unfold refinedBinaryRead
  dsimp only
  rw [refined_binary_input_eq, refined_binary_pack_square hj, refined_shifted_pack_square j hj,
    refined_signed_table_get le_rfl (by omega : min j 289278 + 1 ≤ 289279),
    refined_signed_table_get le_rfl (by omega : j - 289278 ≤ 289279), Option.getD_some,
    Option.getD_some]

end PseudoPrime.PrimeTestBounds.MillerRabin
