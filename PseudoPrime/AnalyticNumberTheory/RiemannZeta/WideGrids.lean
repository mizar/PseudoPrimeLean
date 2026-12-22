/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSeed
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBatch

/-! # Truncated trajectories and continuation on 160 columns -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The sine test at the 540673 nodes uses the exact rational centers.
The allowance includes the arithmetic error in a fixed-point recurrence. -/
@[expose]
def PrefixGrid : Prop :=
  ∀ j : ℕ,
    9152 ≤ j →
      j ≤ 549824 →
      |∑ i : Fin 480, 2 * Real.sin ((wideCenter i : ℝ) * (j / 704 : ℝ)) / (wideCenter i : ℝ)| ≤
        0.960 + 0.00000001

/-- With 23 decimal places of local accuracy each ordinate contributes
at most 2 × 10⁻¹¹ absolute error at any required grid index. -/
theorem prefix_column_error {r c : ℝ} {u : ℕ → ℝ} (hr : 14 ≤ r) (hc : |c| ≤ 1)
    (hd : |c - Real.cos (r / 704)| ≤ 1 / 10 ^ 23) (h0 : u 0 = 0)
    (h1 : |u 1 - wideColumn r 1| ≤ 3 / 10 ^ 23)
    (hu : ∀ j : ℕ, j < 549824 → |u (j + 2) - 2 * c * u (j + 1) + u j| ≤ 1 / 10 ^ 23) {k : ℕ}
    (hk : k ≤ 549824) : |u k - wideColumn r k| ≤ 2 / 10 ^ 11 := by
  let e := fun j ↦ u j - wideColumn r j
  have he : e 0 = 0 := by
    simp only [e, wideColumn, h0, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero, sub_zero]
  have hs (j : ℕ) : |wideColumn r j| ≤ 1 := by
    have hp : 0 < r := by linarith only [hr]
    rw [wideColumn, abs_div, abs_of_pos hp, abs_mul, abs_of_pos two_pos, div_le_iff₀ hp]
    linarith only [hr, Real.abs_sin_le_one (r * (j / 704 : ℝ))]
  have hstep (j : ℕ) (hj : j < 549824) : |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ 3 / 10 ^ 23 := by
    have h := mul_le_mul hd (hs (j + 1)) (abs_nonneg _) (by norm_num only)
    rw [← abs_mul] at h
    dsimp only [e]
    have heq := wide_column_step r j
    apply abs_le.mpr
    constructor <;>
      linarith only [heq, (abs_le.mp h).1, (abs_le.mp h).2, (abs_le.mp (hu j hj)).1,
        (abs_le.mp (hu j hj)).2]
  have he1 : |e 1| ≤ 3 / 10 ^ 23 := h1
  have h := sine_recurrence_prefix hc he he1 hstep k hk
  have hk' : (k : ℝ) ≤ 549824 := by exact_mod_cast hk
  have hb :=
    mul_le_mul hk' (add_le_add_left hk' (1 : ℝ)) (add_nonneg (Nat.cast_nonneg _) one_pos.le)
      (by norm_num only)
  exact h.trans (by linarith only [hb])

/-- Reading a digit at a block-relative index agrees with the global
trajectory throughout the block and the two-digit overlap. -/
private theorem prefix_path_local {p : SineParams} {m j : ℕ}
    (h : ∀ k < 135, wideBlockTest p k = true) (hm : m < 135) (hj : j < 4096 + 2)
    (hg : 4096 * m + j < 4096 * 135) :
    widePath p (4096 * m + j) = sineSample (widePacked p m) j := by
  have he (k i : ℕ) (hi : i < 4096) :
    widePath p (4096 * k + i) = sineSample (widePacked p k) i := by
    rw [widePath, Nat.mul_add_div (by decide : 4096 > 0), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rcases lt_or_ge j 4096 with hl | hl
  · exact he m j hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hk : k < 2 := Nat.lt_of_add_lt_add_left hj
  have hm' : m + 1 < 135 := by linarith only [hg, Nat.zero_le k]
  rw [show 4096 * m + (4096 + k) = 4096 * (m + 1) + k by ring, he _ _ (hk.trans (by decide)),
    sineSample, sineSample, wide_overlap_digit (h m hm), wide_header_digit (h _ hm') hk]

/-- Every update at a relevant grid index has a checked residual,
including the final two updates of each block. -/
private theorem prefix_path_step {p : SineParams} (hc : p.2.2 ≤ 10 ^ 24)
    (h : ∀ k < 135, wideBlockTest p k = true) (j : ℕ) (hj : j < 549824) :
    |widePath p (j + 2) - 2 * ((p.2.2 : ℝ) / 10 ^ 24) * widePath p (j + 1) + widePath p j| ≤
      1 / 10 ^ 23 := by
  let m := j / 4096
  let k := j % 4096
  have hm : m < 135 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hj.trans (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have he : 4096 * m + k = j := Nat.div_add_mod _ _
  have hl (i : ℕ) (hi : i ≤ 2) : widePath p (j + i) = sineSample (widePacked p m) (k + i) := by
    rw [← he, add_assoc]
    exact prefix_path_local h hm (Nat.add_lt_add_of_lt_of_le hk hi) (by linarith only [he, hj, hi])
  rw [hl 2 le_rfl, hl 1 (by decide),
    show widePath p j = sineSample (widePacked p m) k from hl 0 (by decide)]
  have hb := h m hm
  simp only [wideBlockTest, Bool.and_eq_true] at hb
  exact sine_residual_le hc hb.2 hk

/-- Every certified column approximates its exact sine column.
The initial checks and blockwise residuals are the only properties
required of the candidate generator. -/
theorem prefix_path_error (i : Fin 480) {p : SineParams} (hi : wideInitial p (wideCenter i) = true)
    (h : ∀ k < 135, wideBlockTest p k = true) {j : ℕ} (hj : j ≤ 549824) :
    |widePath p j - wideColumn (wideCenter i) j| ≤ 2 / 10 ^ 11 := by
  simp only [wideInitial, decide_eq_true_eq] at hi
  obtain ⟨hc, hp, hz, ha⟩ := hi
  have hr : (14 : ℝ) ≤ wideCenter i := by exact_mod_cast (wide_range i).1.le
  have hs := wide_seed_sound i
  unfold WideStart at hs
  rw [← hc, Int.cast_natCast] at hs
  apply prefix_column_error hr hs.1 hs.2.1 _ _ (prefix_path_step hp h) hj
  · change (Analysis.meshDigit (widePacked p 0) 0 : ℝ) / (sineUnit : ℝ) - 1 = 0
    rw [wide_header_digit (h 0 (by decide)) (by decide), hz, div_self, sub_self]
    exact Nat.cast_ne_zero.mpr (by decide)
  · change
      |(Analysis.meshDigit (widePacked p 0) 1 : ℝ) / (sineUnit : ℝ) - 1 -
            wideColumn (wideCenter i) 1| ≤
        _
    rw [wide_header_digit (h 0 (by decide)) (by decide)]
    exact
      (abs_sub_le _ _ _).trans
        ((add_le_add (path_initial_close ha) hs.2.2).trans (by norm_num only))

/-- The packed checks imply the signed grid estimate for all 540673
nodes. The error budget covers the sum of all 480 column errors. -/
theorem prefix_grid_of_batches {p : Fin 480 → SineParams}
    (hi : ∀ i, wideInitial (p i) (wideCenter i) = true) (h : ∀ k < 135, wideBatchTest p k = true) :
    PrefixGrid := by
  intro j hl hu
  have extract (P : Prop) [Decidable P] (v : Bool) (ht : (decide P && v) = true) : P ∧ v = true :=
    ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1, (Bool.and_eq_true_iff.mp ht).2⟩
  have hb (k : ℕ) (hk : k < 135) :=
    extract (∀ i, wideBlockTest (p i) k = true)
      (wideSumCheck 4096 (9152 - k * 4096) (∑ i, widePacked (p i) k)) (h k hk)
  have he :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ ↦ prefix_path_error i (hi i) (fun k hk ↦ (hb k hk).1 i) hu))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at he
  let m := j / 4096
  let k := j % 4096
  have hm : m < 135 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hu.trans_lt (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have hj : 4096 * m + k = j := Nat.div_add_mod _ _
  have hs : 9152 - m * 4096 ≤ k := Nat.sub_le_iff_le_add.mpr (by linarith only [hl, hj])
  have hx (i : Fin 480) :
    Analysis.meshFits (4096 + 2) (2 * sineUnit) (widePacked (p i) m) = true := by
    have ht := (hb m hm).1 i
    simp only [wideBlockTest, Bool.and_eq_true, sineResidualCheck] at ht
    exact ht.2.1
  have ht : |∑ i, widePath (p i) j| ≤ 0.960 :=
    wide_sum_le (fun i ↦ widePacked (p i) m) hx (hb m hm).2 hs hk
  change |∑ i, wideColumn (wideCenter i) j| ≤ _
  apply abs_le.mpr
  constructor <;>
    linarith only [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp ht).1, (abs_le.mp ht).2]

/-- The sine test at the 297089 nodes uses the exact rational centers.
The allowance includes the arithmetic error in a fixed-point recurrence. -/
@[expose]
def UpperGrid : Prop :=
  ∀ j : ℕ,
    548416 ≤ j →
      j ≤ 845504 →
      |∑ i : Fin 160,
            2 * Real.sin ((wideCenter (upperIndex i) : ℝ) * (j / 704 : ℝ)) /
              (wideCenter (upperIndex i) : ℝ)| ≤
        0.880 + 0.00000001

/-- The continued paths and their sum control every node of the shorter grid. -/
private theorem upper_of_paths {p : Fin 160 → SineParams}
    (hi : ∀ i, wideInitial (p i) (wideCenter (upperIndex i)) = true)
    (hc : ∀ i, ∀ k < 207, wideBlockTest (p i) k = true)
    (hb :
      ∀ k,
        133 ≤ k →
          k < 207 → upperSumCheck 4096 (548416 - k * 4096) (∑ i, widePacked (p i) k) = true) :
    UpperGrid := by
  intro j hl hu
  have he :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ ↦ wide_path_error (upperIndex i) (hi i) (hc i) hu))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at he
  let m := j / 4096
  let k := j % 4096
  have hm : m < 207 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hu.trans_lt (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have hj : 4096 * m + k = j := Nat.div_add_mod _ _
  have hs : 548416 - m * 4096 ≤ k := Nat.sub_le_iff_le_add.mpr (by linarith only [hl, hj])
  have hm' : 133 ≤ m := by linarith only [hj, hk, hl]
  have hx (i : Fin 160) :
    Analysis.meshFits (4096 + 2) (2 * sineUnit) (widePacked (p i) m) = true := by
    have ht := hc i m hm
    simp only [wideBlockTest, Bool.and_eq_true, sineResidualCheck] at ht
    exact ht.2.1
  have ht : |∑ i, widePath (p i) j| ≤ 0.880 :=
    upper_sum_le (fun i ↦ widePacked (p i) m) hx (hb m hm' hm) hs hk
  change |∑ i, wideColumn (wideCenter (upperIndex i)) j| ≤ _
  apply abs_le.mpr
  constructor <;>
    linarith only [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp ht).1, (abs_le.mp ht).2]

/-- The two checks in an upper block supply both the residuals and the sum. -/
private theorem upper_parts (k : ℕ) (h : upperBatch k = true) :
    (∀ i, wideBlockTest (wideParams (upperIndex i)) k = true) ∧
      upperSumCheck 4096 (548416 - k * 4096) (∑ i, widePacked (wideParams (upperIndex i)) k) =
        true := by
  unfold upperBatch at h
  have he := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true he.1, he.2⟩

/-- Recover the already certified residuals for each column of the prefix. -/
private theorem prefix_parts (k : ℕ) (h : wideBatch k = true) :
    ∀ i, wideBlockTest (wideParams i) k = true := by
  unfold wideBatch wideBatchTest at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- Reuse the original Taylor and header checks for the dense prefix. -/
theorem prefix_checked (h : ∀ k < 135, wideBatch k = true) : PrefixGrid := by
  exact prefix_grid_of_batches wide_initial_checked h

/-- Instantiate the continuation with the same scalar parameters. -/
theorem upper_checked (hw : ∀ k < 135, wideBatch k = true)
    (h : ∀ k, 133 ≤ k → k < 207 → upperBatch k = true) : UpperGrid := by
  apply upper_of_paths (p := fun i ↦ wideParams (upperIndex i))
  · exact fun i ↦ wide_initial_checked (upperIndex i)
  · intro i k hk
    rcases lt_or_ge k 133 with hv | hv
    · exact prefix_parts k (hw k (hv.trans (by decide))) (upperIndex i)
    · exact (upper_parts k (h k hv hk)).1 i
  · exact fun k hl hu ↦ (upper_parts k (h k hl hu)).2

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
