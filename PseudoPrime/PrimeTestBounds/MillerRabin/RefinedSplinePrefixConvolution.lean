/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSampleData
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplinePackedPages
import Mathlib.Tactic.Linarith

/-! # Prefix extraction for refined spline convolution coefficients -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Cache a height at an interior index. Beyond the grid the sample is zero,
so unrestricted prefix queries do not need a longer sample table. -/
private def prefixHeight (i : ℕ) : ℤ :=
  if i < 289279 then refinedSplineCachedSample i else 0

/-- The cache is exact at every index, including the zero extension. -/
private theorem prefix_height_eq (i : ℕ) : prefixHeight i = refinedSplineSample (i + 1) := by
  by_cases hi : i < 289279
  · rw [prefixHeight, ite_eq_left hi, refined_spline_cached_sample_eq hi]
  · have ht : 289280 ≤ i + 1 := Nat.succ_le_succ (Nat.le_of_not_gt hi)
    rw [prefixHeight, ite_eq_right hi, refinedSplineSample, ite_eq_left (Or.inr ht)]

/-- Read the sum needed for an offset correction. Truncate the lookup at
the end of the table because later samples vanish. -/
private def prefixHeightSum (m : ℕ) : ℤ :=
  refinedPrefixSum (min m 289279)

/-- The clamped lookup equals the sum over all m sample positions.
Every omitted summand has index beyond the support. -/
private theorem prefix_height_sum_eq (m : ℕ) :
    prefixHeightSum m = ∑ i ∈ Finset.range m, refinedSplineSample (i + 1) := by
  rw [prefixHeightSum, refined_prefix_sum_eq (min_le_right _ _)]
  apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
  intro i hi hn
  have he : 289279 ≤ i :=
    Nat.le_of_not_gt (fun h ↦ hn (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hi) h)))
  rw [refinedSplineSample, ite_eq_left (Or.inr (Nat.succ_le_succ he))]

/-- For m samples with offset a, compute the digits of their square in base B
in pages of `step` digits. The prefix sum removes both linear offset terms at index k. -/
private def prefixReader (m B step : ℕ) (a : ℤ) : ℕ → ℤ :=
  let read := squareReader B m step (fun i ↦ (prefixHeight i + a).toNat)
  fun k ↦ (read k : ℤ) - (2 * a * prefixHeightSum (k + 1) + ((k + 1 : ℕ) : ℤ) * a ^ 2)

/-- Expand the reader as a mathematical digit and the original correction.
The bound on a single digit is sufficient even if some columns carry. -/
private theorem prefix_reader_eq {B step : ℕ} {a : ℤ} (hB : 0 < B) (hs : 0 < step)
    (hd : 2000000000000000 + a < (B : ℤ)) (m k : ℕ) :
    prefixReader m B step a k =
      (((∑ i ∈ Finset.range m, (refinedSplineSample (i + 1) + a).toNat * B ^ i) ^ 2 / B ^ k % B :
            ℕ) :
          ℤ) -
        (2 * a * (∑ i ∈ Finset.range (k + 1), refinedSplineSample (i + 1)) +
          ((k + 1 : ℕ) : ℤ) * a ^ 2) := by
  have h (i : ℕ) : (prefixHeight i + a).toNat < B := by
    apply (Int.toNat_lt_of_ne_zero hB.ne').mpr
    rw [prefix_height_eq]
    exact (add_le_add_left (abs_le.mp (refined_spline_sample_coarse (i + 1))).2 a).trans_lt hd
  unfold prefixReader
  rw [square_reader_eq hB hs _ h]
  simp only [prefix_height_eq, prefix_height_sum_eq]

/-- Use pages of 1024 digits of 118 bits for the supported prefix. On other indices
retain the 200-bit digit formula and its original offset in pages of 512 digits. -/
private def prefixCoefficients (m : ℕ) : ℕ → ℤ :=
  if m ≤ 289279 then
    let read := prefixReader m (2 ^ 118) 1024 20000000000000
    fun k ↦ if k < m then read k else prefixReader m (2 ^ 200) 512 (10 ^ 27) k
  else prefixReader m (2 ^ 200) 512 (10 ^ 27)

/-- Recover coefficient k from m heights. For k below m on the grid this
equals the full convolution. Using the reader keeps all arithmetic local. -/
def refinedPrefixCoefficient (m k : ℕ) : ℤ :=
  prefixCoefficients m k

/-- Even outside the certified range the value is the same digit minus the
same correction as in the original 200-bit formula. No global word is evaluated. -/
private theorem prefix_outside_eq {m k : ℕ} (h : ¬(k < m ∧ m ≤ 289279)) :
    refinedPrefixCoefficient m k =
      (((∑ i ∈ Finset.range m, (refinedSplineSample (i + 1) + 10 ^ 27).toNat * (2 ^ 200 : ℕ) ^ i) ^
                  2 /
                (2 ^ 200 : ℕ) ^ k %
              (2 ^ 200) :
            ℕ) :
          ℤ) -
        (2 * 10 ^ 27 * (∑ i ∈ Finset.range (k + 1), refinedSplineSample (i + 1)) +
          ((k + 1 : ℕ) : ℤ) * (10 ^ 27) ^ 2) := by
  rw [refinedPrefixCoefficient, prefixCoefficients]
  rw [←
    prefix_reader_eq (B := 2 ^ 200) (step := 512) (a := 10 ^ 27) (by decide) (by decide)
      (by decide)]
  by_cases hm : m ≤ 289279
  · simp only [ite_eq_left hm, ite_eq_right (fun hk ↦ h ⟨hk, hm⟩)]
  · rw [ite_eq_right hm]

/-- A packed prefix computes the same coefficient as the full refined
convolution whenever it contains the first `k + 1` interior heights. -/
theorem refined_prefix_coeff_eq {m k : ℕ} (hk : k < m) (hm : m ≤ 289279) :
    refinedPrefixCoefficient m k = refinedSplineConvCoeff k := by
  simp only [refinedPrefixCoefficient, prefixCoefficients, ite_eq_left hm, ite_eq_left hk]
  rw [prefix_reader_eq (by decide) (by decide) (by decide)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hkn : k ≤ n := Nat.le_of_lt_succ hk
  have hfull : k ≤ 289278 := Nat.le_of_lt_succ (hk.trans_le hm)
  have hkk : k < 2 * n + 1 := by
    rw [two_mul]
    exact Nat.lt_succ_of_le (hkn.trans (Nat.le_add_right _ _))
  have hB : (n + 1) * (1040000000000000 : ℕ) ^ 2 < 2 ^ 118 :=
    (Nat.mul_le_mul_right _ hm).trans_lt (by decide)
  have hlo (i : ℕ) (_ : i < n + 1) : 0 ≤ refinedSplineSample (i + 1) + 20000000000000 :=
    neg_le_iff_add_nonneg.mp (refined_sample_between (i + 1)).1
  have hhi (i : ℕ) (_ : i < n + 1) :
    (refinedSplineSample (i + 1) + 20000000000000).toNat ≤ 1040000000000000 := by
    apply Int.toNat_le.mpr
    have h := (refined_sample_between (i + 1)).2
    norm_num only at ⊢
    linarith only [h]
  have h := signed_conv_from_packed_prefix (fun i ↦ refinedSplineSample (i + 1)) hkk hB hlo hhi
  dsimp only at h
  rw [Nat.sub_eq_zero_of_le hkn, min_eq_left hkn, Finset.range_zero, Finset.sum_empty, sub_zero,
    Nat.sub_zero] at h
  rw [refinedSplineConvCoeff, Nat.sub_eq_zero_of_le hfull, min_eq_left hfull, h]

/-- Share the prefix pages among cells. Each cell consumes four consecutive
coefficients, padding with zeros before the first coefficient. -/
def refinedPrefixControls (m : ℕ) : ℕ → ℤ × ℤ × ℤ × ℤ :=
  let read := prefixCoefficients m
  fun j ↦
  let coeff (i : ℕ) := if i < 3 then 0 else read (i - 3)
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
    (if i < 3 then 0 else prefixCoefficients m (i - 3)) =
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
from the paged square of the first 66,560 heights. -/
def refinedBoundaryControls : ℤ × ℤ × ℤ × ℤ :=
  refinedPrefixControls 66560 66559

/-- The controls obtained from the shared prefix square agree exactly with
the controls of the real convolution on the translation boundary cell. -/
theorem refined_boundary_controls_eq : refinedBoundaryControls = refinedSplineControls 66559 :=
  refined_prefix_controls_eq (by decide) (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
