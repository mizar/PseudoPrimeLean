/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSeries
import all PseudoPrime.Analysis.PackedMesh
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpDigits

/-! # Recovering signed frequency sums from packed Taylor columns -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} (p : Fin m → ChirpColumn) (s : Finset (Fin m))

/-- A common hypothesis for every degree in the packed sum. Each
component fits the bias before translation to a natural number. -/
def ColumnBounds : Prop :=
  ∀ i j, j < 11 → |((p i).coeff j).1| ≤ (columnBias : ℤ) ∧ |((p i).coeff j).2| ≤ (columnBias : ℤ)

/-- The sum of translated components fits in 100 bits, even when every
column is assigned to the same frequency. -/
private theorem component_lt (hm : m ≤ 5500) (x : Fin m → ℤ) (hx : ∀ i, |x i| ≤ (columnBias : ℤ)) :
    ∑ i ∈ s, (x i + columnBias).toNat < 2 ^ 100 := by
  have hn : s.card ≤ 5500 :=
    (Finset.card_le_univ s).trans (by simpa only [Fintype.card_fin] using hm)
  have h (i : Fin m) (_ : i ∈ s) : (x i + columnBias).toNat ≤ 2 * columnBias := by
    rw [Int.toNat_le, Nat.cast_mul, Nat.cast_ofNat, two_mul]
    exact add_le_add_left (abs_le.mp (hx i)).2 _
  have hs := Finset.sum_le_card_nsmul s _ _ h
  rw [smul_eq_mul] at hs
  exact (hs.trans (Nat.mul_le_mul_right _ hn)).trans_lt (by decide)

/-- Summing joined words distributes over the two parts before reduction. -/
private theorem sum_join (x y : Fin m → ℕ) (k : ℕ) :
    ∑ i ∈ s, columnJoin (x i) (y i) k = (∑ i ∈ s, x i) + (∑ i ∈ s, y i) * 2 ^ k := by
  simp only [columnJoin, Nat.shiftLeft_eq, Finset.sum_add_distrib, Finset.sum_mul]

/-- The two component sums occupy the two halves of a single mesh digit. -/
private theorem pair_sum (j : ℕ) :
    ∑ i ∈ s, columnPair (p i) j =
      (∑ i ∈ s, (((p i).coeff j).1 + columnBias).toNat) +
        (∑ i ∈ s, (((p i).coeff j).2 + columnBias).toNat) * 2 ^ 100 := by
  unfold columnPair
  exact sum_join s _ _ 100

/-- The sum of the 200-bit pairs cannot carry into the next degree. -/
private theorem pair_lt (hm : m ≤ 5500) (hc : ColumnBounds p) {j : ℕ} (hj : j < 11) :
    ∑ i ∈ s, columnPair (p i) j < Analysis.meshRadix 1 := by
  rw [pair_sum]
  have h1 := component_lt s hm (fun i ↦ ((p i).coeff j).1) (fun i ↦ (hc i j hj).1)
  have h2 := component_lt s hm (fun i ↦ ((p i).coeff j).2) (fun i ↦ (hc i j hj).2)
  rw [Analysis.meshRadix, Nat.shiftLeft_eq, one_mul, mul_one]
  linarith only [h1, h2]

/-- Read a single Taylor degree after adding all selected words.
The induction discards one entire 200-bit pair at each step. -/
private theorem terms_digit (hm : m ≤ 5500) (hc : ColumnBounds p) (n j k : ℕ) (hj : j + n < 11)
    (hk : k ≤ n) :
    Analysis.meshDigit (∑ i ∈ s, columnTerms (p i) j n) k = ∑ i ∈ s, columnPair (p i) (j + k) := by
  induction n generalizing j k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hk, Nat.add_zero]
    simp only [columnTerms, Analysis.meshDigit, show Analysis.meshRadix 0 = 1 by decide,
      Nat.div_one]
    exact Nat.mod_eq_of_lt (pair_lt p s hm hc hj)
  | succ n ih =>
    have hl := pair_lt p s hm hc (lt_of_le_of_lt (Nat.le_add_right _ _) hj)
    have he :
      ∑ i ∈ s, columnTerms (p i) j (n + 1) =
        (∑ i ∈ s, columnPair (p i) j) +
          (∑ i ∈ s, columnTerms (p i) (j + 1) n) * Analysis.meshRadix 1 := by
      simp only [columnTerms]
      rw [show Analysis.meshRadix 1 = 2 ^ 200 by decide]
      exact sum_join s _ _ 200
    rw [he]
    cases k with
    | zero =>
      rw [Analysis.meshDigit, show Analysis.meshRadix 0 = 1 by decide, Nat.div_one,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl, Nat.add_zero]
    | succ
      k =>
      rw [Nat.add_comm k 1, Analysis.mesh_digit_shift,
        Nat.add_mul_div_right _ _ (Analysis.mesh_radix_pos 1), Nat.div_eq_of_lt hl, zero_add, ←
        Nat.add_assoc]
      exact
        ih (j + 1) k
          (by
            rw [Nat.add_right_comm]; exact hj)
          (Nat.le_of_succ_le_succ hk)

/-- The packed sum and number of contributing columns at a single frequency.
The count determines the offset to remove from each of the 22 fields. -/
structure ColumnTotal where
  /-- Sum of the translated Taylor words. -/
  word : ℕ
  /-- Number of translated terms included in the sum. -/
  count : ℕ

/-- Read the pair at degree j and subtract the accumulated translation
from both components. Empty bins yield the zero pair. -/
def ColumnTotal.read (t : ColumnTotal) (j : ℕ) : ℤ × ℤ :=
  let v := Analysis.meshDigit t.word j
  let b : ℤ := ↑(t.count * columnBias)
  (↑(v % 2 ^ 100 : ℕ) - b, ↑(v / 2 ^ 100 : ℕ) - b)

/-- Remove exactly one translation for each member of the selected set. -/
private theorem remove_bias (x : Fin m → ℤ) (hx : ∀ i, |x i| ≤ (columnBias : ℤ)) :
    (↑(∑ i ∈ s, (x i + columnBias).toNat) : ℤ) - ↑(s.card * columnBias) = ∑ i ∈ s, x i := by
  have he (i : Fin m) : ((x i + columnBias).toNat : ℤ) = x i + columnBias :=
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (hx i)).1)
  simp only [Nat.cast_sum, he, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul,
    add_sub_cancel_right]

/-- Reading the sum of any subset of columns gives the two signed sums at
that degree. All carry bounds are independent of the frequency distribution. -/
theorem column_total_read (hm : m ≤ 5500) (hc : ColumnBounds p) (j : ℕ) (hj : j < 11) :
    (ColumnTotal.mk (∑ i ∈ s, columnTerms (p i) 0 10) s.card).read j =
      (∑ i ∈ s, ((p i).coeff j).1, ∑ i ∈ s, ((p i).coeff j).2) := by
  have hl := component_lt s hm (fun i ↦ ((p i).coeff j).1) (fun i ↦ (hc i j hj).1)
  simp only [ColumnTotal.read, terms_digit p s hm hc 10 0 j (by decide) (Nat.le_of_lt_succ hj),
    zero_add, pair_sum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 100), Nat.div_eq_of_lt hl]
  exact Prod.ext (remove_bias s _ (fun i ↦ (hc i j hj).1)) (remove_bias s _ (fun i ↦ (hc i j hj).2))

/-- The frequency selected for each column determines its unique bin.
The sum uses the executable unsigned recurrence once per selected column. -/
def columnBin (k : Fin 4096) : ColumnTotal :=
  let ids := Finset.univ.filter fun i ↦ (p i).freq = k
  ⟨∑ i ∈ ids,
      columnSeries ((p i).start.1 + columnBias).toNat ((p i).start.2 + columnBias).toNat
        ((p i).delta + columnBias).toNat 0 10,
    ids.card⟩

/-- Each frequency bin yields the original signed channel sums whenever
the unsigned recurrence agrees with the bounded Taylor columns. -/
theorem column_bin_read (hm : m ≤ 5500) (hc : ColumnBounds p)
    (he :
      ∀ i,
        columnSeries ((p i).start.1 + columnBias).toNat ((p i).start.2 + columnBias).toNat
            ((p i).delta + columnBias).toNat 0 10 =
          columnTerms (p i) 0 10)
    (j : ℕ) (hj : j < 11) (k : Fin 4096) :
    (columnBin p k).read j = (chirpChannel p Prod.fst j k, chirpChannel p Prod.snd j k) := by
  simp only [columnBin, he, column_total_read p _ hm hc j hj]
  simp only [Finset.sum_filter, chirpChannel, chirpIntBins]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
