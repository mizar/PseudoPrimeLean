/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import Mathlib.Tactic.Linarith

/-! # Prefix extraction for refined spline convolution coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A packed prefix of exactly `m` interior heights, encoded with
200-bit digits and a positive offset for the signed sample values. -/
private def refinedPrefixWord (m : ℕ) : ℕ :=
  packSplineTree 200 12 m (fun i ↦ (refinedSplineSample (i + 1) + 10 ^ 27).toNat)

/-- The balanced word has the mathematical digit expansion of the
requested prefix. -/
private theorem refined_prefix_word_eq (m : ℕ) :
    refinedPrefixWord m =
      ∑ i ∈ Finset.range m, (refinedSplineSample (i + 1) + 10 ^ 27).toNat * (2 ^ 200 : ℕ) ^ i := by
  unfold refinedPrefixWord
  rw [pack_spline_tree_eq, pack_spline_digits_eq]

/-- Sum a consecutive block of signed heights. Balanced subdivision
keeps the kernel evaluator's list recursion local to each leaf. -/
private def refinedHeightSumTree : ℕ → ℕ → ℕ → ℤ
  | 0, start, len => ((List.range len).map (fun i ↦ refinedSplineSample (start + i + 1))).sum
  | depth + 1, start, len =>
    let left := len / 2
    refinedHeightSumTree depth start left + refinedHeightSumTree depth (start + left) (len - left)

/-- The tree evaluates the sum over the specified interval at every
subdivision depth. -/
private theorem refined_height_sum_tree_eq (depth start len : ℕ) :
    refinedHeightSumTree depth start len =
      ∑ i ∈ Finset.range len, refinedSplineSample (start + i + 1) := by
  induction depth generalizing start len with
  | zero =>
    change ((List.range len).map (fun i ↦ refinedSplineSample (start + i + 1))).sum = _
    induction len with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]
  | succ depth ih =>
    let left := len / 2
    have h : left + (len - left) = len := Nat.add_sub_of_le (Nat.div_le_self _ _)
    calc
      refinedHeightSumTree (depth + 1) start len =
          ∑ i ∈ Finset.range (left + (len - left)), refinedSplineSample (start + i + 1) :=
        by simp only [refinedHeightSumTree, ih, Finset.sum_range_add, Nat.add_assoc, left]
      _ = _ := by rw [h]

/-- Sum the signed heights for the offset correction, subdividing at
the same depth as the packed word. -/
private def refinedPrefixHeightSum (m : ℕ) : ℤ :=
  refinedHeightSumTree 12 0 m

/-- The executable height sum visits precisely the requested prefix. -/
private theorem refined_prefix_height_sum_eq (m : ℕ) :
    refinedPrefixHeightSum m = ∑ i ∈ Finset.range m, refinedSplineSample (i + 1) := by
  simp only [refinedPrefixHeightSum, refined_height_sum_tree_eq, Nat.zero_add]

/-- Decode one digit and remove the known offset from all terms with
index sum `k`. The caller supplies the square so several digits can share it. -/
private def refinedPrefixDecode (square k : ℕ) : ℤ :=
  let digit : ℕ := (square >>> (200 * k)) &&& (2 ^ 200 - 1)
  (digit : ℤ) - (2 * 10 ^ 27 * refinedPrefixHeightSum (k + 1) + ((k + 1 : ℕ) : ℤ) * (10 ^ 27) ^ 2)

/-- Decode a coefficient below the length of a packed prefix. The
correction uses only the first `k + 1` heights, since no pair with sum `k`
can reach a later index. -/
def refinedPrefixCoefficient (m k : ℕ) : ℤ :=
  refinedPrefixDecode (refinedPrefixWord m ^ 2) k

/-- A packed prefix computes the same coefficient as the full refined
convolution whenever it contains the first `k + 1` interior heights. -/
theorem refined_prefix_coeff_eq {m k : ℕ} (hk : k < m) (hm : m ≤ 289279) :
    refinedPrefixCoefficient m k = refinedSplineConvCoeff k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hkn : k ≤ n := Nat.le_of_lt_succ hk
  have hfull : k ≤ 289278 := Nat.le_of_lt_succ (hk.trans_le hm)
  have hkk : k < 2 * n + 1 := by
    rw [two_mul]
    exact Nat.lt_succ_of_le (hkn.trans (Nat.le_add_right _ _))
  have hB : (n + 1) * (2 * 10 ^ 27 : ℕ) ^ 2 < 2 ^ 200 :=
    (Nat.mul_le_mul_right _ hm).trans_lt (by decide)
  have hlo (i : ℕ) (_ : i < n + 1) : 0 ≤ refinedSplineSample (i + 1) + 10 ^ 27 :=
    neg_le_iff_add_nonneg.mp (abs_le.mp (refined_spline_sample_abs_le (i + 1))).1
  have hhi (i : ℕ) (_ : i < n + 1) :
    (refinedSplineSample (i + 1) + 10 ^ 27).toNat ≤ 2 * 10 ^ 27 := by
    apply Int.toNat_le.mpr
    have h := (abs_le.mp (refined_spline_sample_abs_le (i + 1))).2
    norm_num only at h ⊢
    linarith only [h]
  have h := signed_conv_from_packed_prefix (fun i ↦ refinedSplineSample (i + 1)) hkk hB hlo hhi
  dsimp only at h
  rw [Nat.sub_eq_zero_of_le hkn, min_eq_left hkn, Finset.range_zero, Finset.sum_empty, sub_zero,
    Nat.sub_zero, ← refined_prefix_word_eq, ← refined_prefix_height_sum_eq] at h
  rw [refinedSplineConvCoeff, Nat.sub_eq_zero_of_le hfull, min_eq_left hfull, h,
    refinedPrefixCoefficient, refinedPrefixDecode, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow_mul]

/-- Compute controls from a square of the first `m` heights. The square
can be shared across requests for several cells of the same prefix. -/
def refinedPrefixControls (m : ℕ) : ℕ → ℤ × ℤ × ℤ × ℤ :=
  let square := refinedPrefixWord m ^ 2
  fun j ↦
  let coeff (i : ℕ) := if i < 3 then 0 else refinedPrefixDecode square (i - 3)
  let u := coeff j
  let v := coeff (j + 1)
  let w := coeff (j + 2)
  let z := coeff (j + 3)
  (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z)

/-- A cell in the prefix has the same four Bernstein controls as the full
convolution. The statement includes the leading zero padding. -/
theorem refined_prefix_controls_eq {m j : ℕ} (hj : j < m) (hm : m ≤ 289279) :
    refinedPrefixControls m j = refinedSplineControls j := by
  have hcoeff (i : ℕ) (hi : i ≤ j + 3) :
    (if i < 3 then 0 else refinedPrefixDecode (refinedPrefixWord m ^ 2) (i - 3)) =
      (if i < 3 then 0 else refinedSplineConvCoeff (i - 3)) := by
    by_cases h : i < 3
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact refined_prefix_coeff_eq ((Nat.sub_le_of_le_add hi).trans_lt hj) hm
  rw [refined_spline_controls_eq, refinedPrefixControls]
  dsimp only
  rw [hcoeff _ (Nat.le_add_right j 3), hcoeff _ (Nat.add_le_add_left (by decide : 1 ≤ 3) j),
    hcoeff _ (Nat.add_le_add_left (by decide : 2 ≤ 3) j), hcoeff _ le_rfl]

/-- Compute the four controls of the cell immediately to the left of zero
from one square of the first 66,560 heights. -/
def refinedBoundaryControls : ℤ × ℤ × ℤ × ℤ :=
  refinedPrefixControls 66560 66559

/-- The controls obtained from the shared prefix square agree exactly with
the controls of the real convolution on the translation boundary cell. -/
theorem refined_boundary_controls_eq : refinedBoundaryControls = refinedSplineControls 66559 :=
  refined_prefix_controls_eq (by decide) (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
