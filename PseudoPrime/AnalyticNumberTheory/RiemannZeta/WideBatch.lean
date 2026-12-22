/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSeed
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked

/-! # Packed sine tests for the extended grid -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Lower and upper comparisons on a packed sum of 480 columns.
Drop the initial skip digits, which precede the interval of interest. -/
def wideSumCheck (n skip x : ℕ) : Bool :=
  let d := 960 * sineUnit / 1000
  let lo := (480 * sineUnit - d) * Analysis.meshOnes (n - skip)
  let hi := (480 * sineUnit + d) * Analysis.meshOnes (n - skip)
  let u := x >>> (200 * skip)
  Analysis.meshDiff (n - skip) (2 * sineUnit) lo u &&
    Analysis.meshDiff (n - skip) (2 * sineUnit) u hi

/-- Both comparisons hold placewise. The lower comparison also
ensures that there is headroom for the upper comparison. -/
private theorem wide_sum_digit_bounds {n skip x j : ℕ} (h : wideSumCheck n skip x = true)
    (hs : skip ≤ j) (hj : j < n) :
    480 * sineUnit - 960 * sineUnit / 1000 ≤ Analysis.meshDigit x j ∧
      Analysis.meshDigit x j ≤ 480 * sineUnit + 960 * sineUnit / 1000 := by
  let u := x >>> (200 * skip)
  let l := 480 * sineUnit - 960 * sineUnit / 1000
  let r := 480 * sineUnit + 960 * sineUnit / 1000
  have hm : j - skip < n - skip := Nat.sub_lt_sub_right hs hj
  have hl (i : ℕ) (hi : i < n - skip) :
    l ≤ Analysis.meshDigit u i ∧ Analysis.meshDigit u i < l + 2 * sineUnit := by
    have he :=
      Analysis.mesh_diff_bounds (by decide : 0 < 2 * sineUnit)
        (by decide : 2 * sineUnit ≤ Analysis.meshRadix 1) (Bool.and_eq_true_iff.mp h).1 hi
        (by
          intro k hk
          rw [Analysis.mesh_digit_const (hk.trans_lt hi) (by decide : l < Analysis.meshRadix 1)]
          decide)
    rw [Analysis.mesh_digit_const hi (by decide : l < Analysis.meshRadix 1)] at he
    exact he
  have hu :=
    Analysis.mesh_diff_bounds (by decide : 0 < 2 * sineUnit)
      (by decide : 2 * sineUnit ≤ Analysis.meshRadix 1) (Bool.and_eq_true_iff.mp h).2 hm
      (by
        intro i hi
        exact (Nat.add_le_add_right (hl i (hi.trans_lt hm)).2.le _).trans (by decide))
  rw [Analysis.mesh_digit_const hm (by decide : r < Analysis.meshRadix 1)] at hu
  have he : Analysis.meshDigit u (j - skip) = Analysis.meshDigit x j := by
    rw [show u = _ from rfl, next_digit, Nat.sub_add_cancel hs]
  rw [← he]
  exact ⟨(hl _ hm).1, hu.1⟩

/-- Unpack the sum test and remove the 480 offsets. Each digit
bounds the sum of the signed samples before taking absolute values. -/
theorem wide_sum_le {n skip j : ℕ} (x : Fin 480 → ℕ)
    (hx : ∀ i, Analysis.meshFits (n + 2) (2 * sineUnit) (x i) = true)
    (h : wideSumCheck n skip (∑ i, x i) = true) (hs : skip ≤ j) (hj : j < n) :
    |∑ i, sineSample (x i) j| ≤ 0.960 := by
  have he := wide_sum_digit_bounds h hs hj
  have hf :=
    Analysis.mesh_digit_sum Finset.univ x (j := j) (W := 2 * sineUnit)
      (by
        rw [Finset.card_univ, Fintype.card_fin]; decide)
      (fun i _ k hk ↦
        (Analysis.mesh_fits_lt (by decide) (by decide) (hx i)
            ((hk.trans_lt hj).trans_le (Nat.le_add_right _ _))).le)
  rw [hf] at he
  have hl := (Nat.cast_le (α := ℝ)).mpr he.1
  have hu := (Nat.cast_le (α := ℝ)).mpr he.2
  simp only [sineSample, Finset.sum_sub_distrib, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat, sineUnit,
    Nat.cast_pow]
  norm_num only [sineUnit] at hl hu
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu]

/-- Proposed values for the first two slots of the block. -/
def wideHeader (p : SineParams) (m : ℕ) : ℕ :=
  let w := tiltMul (tiltPower (tiltDyadic p.1 12) m 8) (p.2.1, 0)
  (tiltBlock p.1 w 1).2

/-- One candidate block includes two lookahead digits so the last
two local residuals check the join with the next block. -/
def widePacked (p : SineParams) (m : ℕ) : ℕ :=
  let w := tiltMul (tiltPower (tiltDyadic p.1 12) m 8) (p.2.1, 0)
  (tiltBlock p.1 w 12).2 + (wideHeader p (m + 1) <<< (200 * 4096))

/-- Verify both boundary pairs and all local residuals. -/
def wideBlockTest (p : SineParams) (m : ℕ) : Bool :=
  let x := widePacked p m
  (x % Analysis.meshRadix 2 == wideHeader p m) && (x >>> (200 * 4096) == wideHeader p (m + 1)) &&
    sineResidualCheck 4096 p.2.2 x

/-- Verify all 480 columns and their simultaneous sum. -/
def wideBatchTest (p : Fin 480 → SineParams) (m : ℕ) : Bool :=
  (decide (∀ i, wideBlockTest (p i) m = true)) &&
    wideSumCheck 4096 (9152 - m * 4096) (∑ i, widePacked (p i) m)

/-- Read a trajectory by block number and index within that block. -/
noncomputable def widePath (p : SineParams) (j : ℕ) : ℝ :=
  sineSample (widePacked p (j / 4096)) (j % 4096)

/-- Starting conditions relate the generated block to the Taylor seeds.
Only the first two digits and the scalar cosine require this check. -/
def wideInitial (p : SineParams) (r : ℚ) : Bool :=
  let y := wideHeader p 0
  let a := wideSeed r
  let d : ℤ := sineUnit
  decide
    ((p.2.2 : ℤ) = a.1 ∧
      p.2.2 ≤ 10 ^ 24 ∧
      Analysis.meshDigit y 0 = sineUnit ∧
      |((Analysis.meshDigit y 1 : ℤ) - d) * 10 ^ 24 - a.2 * d| ≤ 10 * d)

/-- The certified header is exactly the first pair of block digits. -/
private theorem wide_header_digit {p : SineParams} {m j : ℕ} (h : wideBlockTest p m = true)
    (hj : j < 2) :
    Analysis.meshDigit (widePacked p m) j = Analysis.meshDigit (wideHeader p m) j := by
  simp only [wideBlockTest, Bool.and_eq_true, beq_iff_eq] at h
  have he : widePacked p m % Analysis.meshRadix 2 = wideHeader p m := h.1.1
  rw [← he, Analysis.mesh_digit_mod hj]

/-- The second pair of overlap digits is exactly the header of the
next block. The tail in the last block only serves as lookahead. -/
private theorem wide_overlap_digit {p : SineParams} {m j : ℕ} (h : wideBlockTest p m = true) :
    Analysis.meshDigit (widePacked p m) (4096 + j) =
      Analysis.meshDigit (wideHeader p (m + 1)) j := by
  simp only [wideBlockTest, Bool.and_eq_true, beq_iff_eq] at h
  have he : widePacked p m >>> (200 * 4096) = wideHeader p (m + 1) := h.1.2
  rw [add_comm 4096, ← next_digit (widePacked p m) j 4096, he]

/-- Reading a digit at a block-relative index agrees with the global
trajectory throughout the block and the two-digit overlap. -/
private theorem wide_path_local {p : SineParams} {m j : ℕ} (h : ∀ k < 207, wideBlockTest p k = true)
    (hm : m < 207) (hj : j < 4096 + 2) (hg : 4096 * m + j < 4096 * 207) :
    widePath p (4096 * m + j) = sineSample (widePacked p m) j := by
  have he (k i : ℕ) (hi : i < 4096) :
    widePath p (4096 * k + i) = sineSample (widePacked p k) i := by
    rw [widePath, Nat.mul_add_div (by decide : 4096 > 0), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rcases lt_or_ge j 4096 with hl | hl
  · exact he m j hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hk : k < 2 := Nat.lt_of_add_lt_add_left hj
  have hm' : m + 1 < 207 := by linarith only [hg, Nat.zero_le k]
  rw [show 4096 * m + (4096 + k) = 4096 * (m + 1) + k by ring, he _ _ (hk.trans (by decide)),
    sineSample, sineSample, wide_overlap_digit (h m hm), wide_header_digit (h _ hm') hk]

/-- Every update at a relevant grid index has a checked residual,
including the final two updates of each block. -/
private theorem wide_path_step {p : SineParams} (hc : p.2.2 ≤ 10 ^ 24)
    (h : ∀ k < 207, wideBlockTest p k = true) (j : ℕ) (hj : j < 845504) :
    |widePath p (j + 2) - 2 * ((p.2.2 : ℝ) / 10 ^ 24) * widePath p (j + 1) + widePath p j| ≤
      1 / 10 ^ 23 := by
  let m := j / 4096
  let k := j % 4096
  have hm : m < 207 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hj.trans (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have he : 4096 * m + k = j := Nat.div_add_mod _ _
  have hl (i : ℕ) (hi : i ≤ 2) : widePath p (j + i) = sineSample (widePacked p m) (k + i) := by
    rw [← he, add_assoc]
    exact wide_path_local h hm (Nat.add_lt_add_of_lt_of_le hk hi) (by linarith only [he, hj, hi])
  rw [hl 2 le_rfl, hl 1 (by decide),
    show widePath p j = sineSample (widePacked p m) k from hl 0 (by decide)]
  have hb := h m hm
  simp only [wideBlockTest, Bool.and_eq_true] at hb
  exact sine_residual_le hc hb.2 hk

/-- Every certified column approximates its exact sine column.
The initial checks and blockwise residuals are the only properties
required of the candidate generator. -/
theorem wide_path_error (i : Fin 480) {p : SineParams} (hi : wideInitial p (wideCenter i) = true)
    (h : ∀ k < 207, wideBlockTest p k = true) {j : ℕ} (hj : j ≤ 845504) :
    |widePath p j - wideColumn (wideCenter i) j| ≤ 2 / 10 ^ 11 := by
  simp only [wideInitial, decide_eq_true_eq] at hi
  obtain ⟨hc, hp, hz, ha⟩ := hi
  have hr : (14 : ℝ) ≤ wideCenter i := by exact_mod_cast (wide_range i).1.le
  have hs := wide_seed_sound i
  unfold WideStart at hs
  rw [← hc, Int.cast_natCast] at hs
  apply wide_column_error hr hs.1 hs.2.1 _ _ (wide_path_step hp h) hj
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

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
