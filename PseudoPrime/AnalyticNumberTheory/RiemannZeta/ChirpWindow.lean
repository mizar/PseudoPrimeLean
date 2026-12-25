/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSource

/-! # Local reads of a packed convolution in 32-sample windows -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Retain n consecutive digits from a packed word, with the same bias.
Only indices below n are used in the window. -/
def ChirpWord.window (p : ChirpWord) (a n : ℕ) : ChirpWord :=
  ⟨(p.data >>> (200 * a)) &&& (Analysis.meshRadix n - 1), p.bias⟩

/-- Masking discards only digits beyond n, and shifting translates the digit index. -/
theorem ChirpWord.window_read (p : ChirpWord) (a : ℕ) {i n : ℕ} (hi : i < n) :
    (p.window a n).read i = p.read (a + i) := by
  have he : (p.window a n).data = p.data / Analysis.meshRadix a % Analysis.meshRadix n := by
    simp only [window, Analysis.meshRadix, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [read_eq, read_eq, he, Analysis.mesh_digit_mod hi, Analysis.mesh_digit_shift]
  rfl

/-- Split each 4096-digit word first into 512-digit pieces, then into rows.
A fallback evaluation uses only 32 digits from each of the 44 products. -/
def ChirpWord.row (p : ChirpWord) (r : ℕ) : ChirpWord :=
  (p.window (512 * (r / 16)) 512).window (32 * (r % 16)) 32

/-- The two windows preserve every signed digit of the specified row. -/
theorem ChirpWord.row_read (p : ChirpWord) (r : ℕ) {i : ℕ} (hi : i < 32) :
    (p.row r).read i = p.read (32 * r + i) := by
  have hr : r % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hb : 32 * (r % 16) + i < 512 := by linarith only [hi, hr]
  have he : 512 * (r / 16) + 32 * (r % 16) = 32 * r := by
    rw [show 512 = 32 * 16 by decide, mul_assoc, ← mul_add, Nat.div_add_mod]
  rw [row, window_read _ _ hi, window_read _ _ hb, ← add_assoc, he]

/-- Reading the whole local word is equivalent to the original strip slice. -/
theorem ChirpWord.row_slice (p : ChirpWord) (r : ℕ) :
    (p.row r).slice 0 32 = p.slice (32 * r) 32 := by
  rw [slice_eq, slice_eq]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.zero_add, row_read _ _ (Finset.mem_range.mp hi)]

/-- Restrict all four components of a layer to the same row. -/
def ChirpLayer.row (r : ℕ) (p : ChirpLayer) : ChirpLayer :=
  ⟨p.ac.row r, p.bd.row r, p.ad.row r, p.bc.row r⟩

/-- Both diagonal projections agree exactly after restriction to local rows.
Induct simultaneously over the layers and the list of weights. -/
private theorem row_project (ps : List ChirpLayer) (ws : List ℤ) (r : ℕ) :
    chirpProject (ps.map (ChirpLayer.row r)) ws 0 = chirpProject ps ws (32 * r) := by
  induction ps generalizing ws with
  | nil => rfl
  | cons p ps ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      specialize ih ws
      unfold chirpProject at ih
      simp only [chirpProject, List.map_cons, List.zip_cons_cons, List.foldr_cons, ih,
        ChirpLayer.row, ChirpWord.row_slice]

/-- For an individual fallback point, the local layers yield the same
Horner accumulator for any initial amplitude and row weight. -/
private theorem row_fold (ps : List ChirpLayer) (r : ℕ) {i : ℕ} (hi : i < 32) (h x y : ℤ) :
    chirpFold (ps.map (ChirpLayer.row r)) i h x y = chirpFold ps (32 * r + i) h x y := by
  simp only [chirpFold, List.foldl_map, ChirpLayer.read, ChirpLayer.row, ChirpWord.row_read _ _ hi]

/-- Shift the sample by half a block and keep its original intra-row index. -/
private theorem shifted_index (r : ℕ) {i : ℕ} (hi : i < 32) :
    (2048 + (32 * r + i)) % 4096 = 32 * ((64 + r) % 128) + i := by
  have hr : (64 + r) % 128 ≤ 127 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have he : (2048 + 32 * r) % 4096 = 32 * ((64 + r) % 128) := by
    rw [show 2048 + 32 * r = 32 * (64 + r) by rw [mul_add], show 4096 = 32 * 128 by decide,
      Nat.mul_mod_mul_left]
  rw [← add_assoc, ← Nat.mod_add_mod, he, Nat.mod_eq_of_lt (by linarith only [hi, hr])]

/-- The first strip test and the optional 32 individual reads share
the same short words, with the 2048-sample cyclic shift applied in rows. -/
def windowGroup (ps : List ChirpLayer) (u v : ChirpWord) (G t r : ℕ) : Bool :=
  let j := (64 + r) % 128
  let qs := ps.map (ChirpLayer.row j)
  chirpStrips qs (chirpWeights G r) 0 ||
    (List.range 32).all fun i ↦
      chirpDiagonalSlot (chirpProject qs (chirpWeights G r) 0) i ||
        chirpBelow
          (chirpFold qs i ((↑(32 * r + i) : ℤ) - 2048) ((u.row j).read i) ((v.row j).read i)) t

/-- Replacing every pointwise read and the two projections by their
short-word implementations preserves the row, digit and direct tests. -/
theorem window_group_eq (ps : List ChirpLayer) (u v : ChirpWord) (G t r : ℕ) :
    windowGroup ps u v G t r = chirpGroup ps u v G t r := by
  have he := shifted_index r (i := 0) (by decide)
  simp only [Nat.add_zero] at he
  simp only [windowGroup, chirpGroup, chirpStrips, row_project, he]
  apply congrArg (fun x ↦ _ || x)
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hl := List.mem_range.mp hi
  simp only [chirpWordCheck, shifted_index r hl, ChirpWord.row_read _ _ hl, row_fold _ _ hl]

/-- Check all rows using short windows of the packed products. -/
def ChirpSource.windowCheck (p : ChirpSource) (G t : ℕ) : Bool :=
  let ps := p.terms.map p.layer
  let u : ChirpWord := ⟨p.cosWord, 2 * 2 ^ 80⟩
  let v : ChirpWord := ⟨p.sinWord, 2 * 2 ^ 80⟩
  (List.range 128).all fun r ↦ windowGroup ps u v G t r

/-- All 128 row tests agree, for arbitrary input words and thresholds. -/
theorem ChirpSource.window_check_eq (p : ChirpSource) (G t : ℕ) :
    p.windowCheck G t = p.check G t := by
  simp only [windowCheck, check, window_group_eq]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
