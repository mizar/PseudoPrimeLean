/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePacked
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints

/-! # Integer proposals for simultaneous sine checks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Untrusted proposal parameters for one column: a complex rotation,
an amplitude and a cosine coefficient. The checker verifies the output
independently of the method of generating these numbers. -/
abbrev SineParams :=
  (ℤ × ℤ) × ℕ × ℕ

/-- Generate the upper half of a block by a fixed-point rotation.
The mask removes the low multiplication residues in each digit. -/
def tiltPack (n : ℕ) (c s : ℤ) (x y : ℕ) : ℕ :=
  let d : ℤ := sineUnit
  let v := c * x + s * y + d * (d - c - s) * (Analysis.meshOnes n : ℤ)
  (v.toNat >>> 96) &&& ((2 * sineUnit - 1) * Analysis.meshOnes n)

/-- Fixed-point complex product for the proposal only. -/
def tiltMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  ((u.1 * v.1 - u.2 * v.2) / sineUnit, (u.1 * v.2 + u.2 * v.1) / sineUnit)

/-- Repeated squaring gives the rotation by a power-of-two distance. -/
def tiltDyadic (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | k + 1 =>
    let t := tiltDyadic z k
    tiltMul t t

/-- Compute the proposed initial phase of block m by binary powering. -/
def tiltPower (z : ℤ × ℤ) (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (sineUnit, 0)
  | k + 1 =>
    let v := tiltPower z m k
    if m.testBit k then tiltMul v (tiltDyadic z k) else v

/-- Build both coordinate blocks by successive doubling. Only the
imaginary coordinate is used in the final check. -/
def tiltBlock (z w : ℤ × ℤ) : ℕ → ℕ × ℕ
  | 0 => ((sineUnit + w.1).toNat, (sineUnit + w.2).toNat)
  | k + 1 =>
    let p := tiltBlock z w k
    let u := tiltDyadic z k
    let n := 2 ^ k
    (p.1 + (tiltPack n u.1 (-u.2) p.1 p.2 <<< (200 * n)),
      p.2 + (tiltPack n u.2 u.1 p.1 p.2 <<< (200 * n)))

/-- Proposed values for the first two slots of the block. -/
def sineHeader (p : SineParams) (m : ℕ) : ℕ :=
  let w := tiltMul (tiltPower (tiltDyadic p.1 12) m 7) (p.2.1, 0)
  (tiltBlock p.1 w 1).2

/-- One candidate block includes two lookahead digits so the last
two local residuals check the join with the next block. -/
def sinePacked (p : SineParams) (m : ℕ) : ℕ :=
  let w := tiltMul (tiltPower (tiltDyadic p.1 12) m 7) (p.2.1, 0)
  (tiltBlock p.1 w 12).2 + (sineHeader p (m + 1) <<< (200 * 4096))

/-- Verify both boundary pairs and all local residuals. -/
def sineBlockTest (p : SineParams) (m : ℕ) : Bool :=
  let x := sinePacked p m
  (x % Analysis.meshRadix 2 == sineHeader p m) && (x >>> (200 * 4096) == sineHeader p (m + 1)) &&
    sineResidualCheck 4096 p.2.2 x

/-- Verify all 300 columns and their simultaneous sum. -/
def sineBatchTest (p : Fin 300 → SineParams) (m : ℕ) : Bool :=
  (decide (∀ i, sineBlockTest (p i) m = true)) &&
    sineSumCheck 4096 (6656 - m * 4096) (∑ i, sinePacked (p i) m)

/-- Read a trajectory by block number and index within that block. -/
noncomputable def sinePath (p : SineParams) (j : ℕ) : ℝ :=
  sineSample (sinePacked p (j / 4096)) (j % 4096)

/-- Starting conditions relate the generated block to the Taylor seeds.
Only the first two digits and the scalar cosine require this check. -/
def sineInitial (p : SineParams) (r : ℚ) : Bool :=
  let y := sineHeader p 0
  let a := triangleSeed r
  let d : ℤ := sineUnit
  decide
    ((p.2.2 : ℤ) = a.1 ∧
      p.2.2 ≤ 10 ^ 24 ∧
      Analysis.meshDigit y 0 = sineUnit ∧
      |((Analysis.meshDigit y 1 : ℤ) - d) * 10 ^ 24 - a.2 * d| ≤ 10 * d)

/-- The certified header is exactly the first pair of block digits. -/
private theorem header_digit {p : SineParams} {m j : ℕ} (h : sineBlockTest p m = true)
    (hj : j < 2) :
    Analysis.meshDigit (sinePacked p m) j = Analysis.meshDigit (sineHeader p m) j := by
  simp only [sineBlockTest, Bool.and_eq_true, beq_iff_eq] at h
  have he : sinePacked p m % Analysis.meshRadix 2 = sineHeader p m := h.1.1
  rw [← he, Analysis.mesh_digit_mod hj]

/-- The second pair of overlap digits is exactly the header of the
next block. The tail in the last block only serves as lookahead. -/
private theorem overlap_digit {p : SineParams} {m j : ℕ} (h : sineBlockTest p m = true) :
    Analysis.meshDigit (sinePacked p m) (4096 + j) =
      Analysis.meshDigit (sineHeader p (m + 1)) j := by
  simp only [sineBlockTest, Bool.and_eq_true, beq_iff_eq] at h
  have he : sinePacked p m >>> (200 * 4096) = sineHeader p (m + 1) := h.1.2
  rw [add_comm 4096, ← next_digit (sinePacked p m) j 4096, he]

/-- Reading a digit at a block-relative index agrees with the global
trajectory throughout the block and the two-digit overlap. -/
private theorem path_local {p : SineParams} {m j : ℕ} (h : ∀ k < 96, sineBlockTest p k = true)
    (hm : m < 96) (hj : j < 4096 + 2) (hg : 4096 * m + j < 4096 * 96) :
    sinePath p (4096 * m + j) = sineSample (sinePacked p m) j := by
  have he (k i : ℕ) (hi : i < 4096) :
    sinePath p (4096 * k + i) = sineSample (sinePacked p k) i := by
    rw [sinePath, Nat.mul_add_div (by decide : 4096 > 0), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rcases lt_or_ge j 4096 with hl | hl
  · exact he m j hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hk : k < 2 := Nat.lt_of_add_lt_add_left hj
  have hm' : m + 1 < 96 := by linarith only [hg, Nat.zero_le k]
  rw [show 4096 * m + (4096 + k) = 4096 * (m + 1) + k by ring, he _ _ (hk.trans (by decide)),
    sineSample, sineSample, overlap_digit (h m hm), header_digit (h _ hm') hk]

/-- Every update at a relevant grid index has a checked residual,
including the final two updates of each block. -/
private theorem path_step {p : SineParams} (hc : p.2.2 ≤ 10 ^ 24)
    (h : ∀ k < 96, sineBlockTest p k = true) (j : ℕ) (hj : j < 389632) :
    |sinePath p (j + 2) - 2 * ((p.2.2 : ℝ) / 10 ^ 24) * sinePath p (j + 1) + sinePath p j| ≤
      1 / 10 ^ 23 := by
  let m := j / 4096
  let k := j % 4096
  have hm : m < 96 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hj.trans (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have he : 4096 * m + k = j := Nat.div_add_mod _ _
  have hl (i : ℕ) (hi : i ≤ 2) : sinePath p (j + i) = sineSample (sinePacked p m) (k + i) := by
    rw [← he, add_assoc]
    exact path_local h hm (Nat.add_lt_add_of_lt_of_le hk hi) (by linarith only [he, hj, hi])
  rw [hl 2 le_rfl, hl 1 (by decide),
    show sinePath p j = sineSample (sinePacked p m) k from hl 0 (by decide)]
  have hb := h m hm
  simp only [sineBlockTest, Bool.and_eq_true] at hb
  exact sine_residual_le hc hb.2 hk

/-- A checked initial digit differs from the certified decimal
starting value by at most 10⁻²³. -/
private theorem path_initial_close {x : ℕ} {a : ℤ}
    (h : |((x : ℤ) - (sineUnit : ℤ)) * 10 ^ 24 - a * (sineUnit : ℤ)| ≤ 10 * (sineUnit : ℤ)) :
    |(x : ℝ) / (sineUnit : ℝ) - 1 - (a : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 23 := by
  have ht := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_abs, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, sineUnit, Nat.cast_pow, Nat.cast_ofNat] at ht
  simp only [sineUnit, Nat.cast_pow, Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ht).1, (abs_le.mp ht).2]

/-- Every certified column approximates its exact sine column.
The initial checks and blockwise residuals are the only properties
required of the candidate generator. -/
theorem sine_path_error (i : Fin 300) {p : SineParams}
    (hi : sineInitial p (triangleCenter i) = true) (h : ∀ k < 96, sineBlockTest p k = true) {j : ℕ}
    (hj : j ≤ 389632) : |sinePath p j - sineColumn (triangleCenter i) j| ≤ 1 / 10 ^ 11 := by
  simp only [sineInitial, decide_eq_true_eq] at hi
  obtain ⟨hc, hp, hz, ha⟩ := hi
  have hr : (14 : ℝ) ≤ triangleCenter i := by exact_mod_cast (centers_range i).1.le
  have hs := triangle_seed_sound i
  unfold SineStart at hs
  rw [← hc, Int.cast_natCast] at hs
  apply sine_column_error hr hs.1 hs.2.1 _ _ (path_step hp h) hj
  · change (Analysis.meshDigit (sinePacked p 0) 0 : ℝ) / (sineUnit : ℝ) - 1 = 0
    rw [header_digit (h 0 (by decide)) (by decide), hz, div_self, sub_self]
    exact Nat.cast_ne_zero.mpr (by decide)
  · change
      |(Analysis.meshDigit (sinePacked p 0) 1 : ℝ) / (sineUnit : ℝ) - 1 -
            sineColumn (triangleCenter i) 1| ≤
        _
    rw [header_digit (h 0 (by decide)) (by decide)]
    exact
      (abs_sub_le _ _ _).trans
        ((add_le_add (path_initial_close ha) hs.2.2).trans (by norm_num only))

/-- The packed checks imply the signed grid estimate for all 382977
nodes. The error budget covers the sum of all 300 column errors. -/
theorem sine_grid_of_batches {p : Fin 300 → SineParams}
    (hi : ∀ i, sineInitial (p i) (triangleCenter i) = true)
    (h : ∀ k < 96, sineBatchTest p k = true) : TriangleSineGrid := by
  intro j hl hu
  have extract (P : Prop) [Decidable P] (v : Bool) (ht : (decide P && v) = true) : P ∧ v = true :=
    ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1, (Bool.and_eq_true_iff.mp ht).2⟩
  have hb (k : ℕ) (hk : k < 96) :=
    extract (∀ i, sineBlockTest (p i) k = true)
      (sineSumCheck 4096 (6656 - k * 4096) (∑ i, sinePacked (p i) k)) (h k hk)
  have he :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ ↦ sine_path_error i (hi i) (fun k hk ↦ (hb k hk).1 i) hu))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at he
  let m := j / 4096
  let k := j % 4096
  have hm : m < 96 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr (hu.trans_lt (by decide))
  have hk : k < 4096 := Nat.mod_lt _ (by decide)
  have hj : 4096 * m + k = j := Nat.div_add_mod _ _
  have hs : 6656 - m * 4096 ≤ k := Nat.sub_le_iff_le_add.mpr (by linarith only [hl, hj])
  have hx (i : Fin 300) :
    Analysis.meshFits (4096 + 2) (2 * sineUnit) (sinePacked (p i) m) = true := by
    have ht := (hb m hm).1 i
    simp only [sineBlockTest, Bool.and_eq_true, sineResidualCheck] at ht
    exact ht.2.1
  have ht : |∑ i, sinePath (p i) j| ≤ 0.885 :=
    sine_sum_le (fun i ↦ sinePacked (p i) m) hx (hb m hm).2 hs hk
  change |∑ i, sineColumn (triangleCenter i) j| ≤ _
  apply abs_le.mpr
  constructor <;>
    linarith only [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp ht).1, (abs_le.mp ht).2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
