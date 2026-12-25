/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPairDigits

/-! # Checking both projections and Horner fallback with paired words -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Read the selected 32 digits from their 512-digit page. -/
def ChirpWord.pageSlice (p : ChirpWord) (j : ℕ) : ℤ :=
  (p.window (512 * (j / 16)) 512).slice (32 * (j % 16)) 32

/-- Project the combined rows with the same weights as in the original check. -/
def pairProject (j : ℕ) : List (ChirpWord × ChirpWord) → List ℤ → ℤ × ℤ
  | p :: ps, w :: ws =>
    let acc := pairProject j ps ws
    if w == 0 then acc else (w * p.1.pageSlice j + acc.1, w * p.2.pageSlice j + acc.2)
  | _, _ => (0, 0)

/-- Extract the two short words needed for pointwise evaluation of a failed strip. -/
def pairRow (j : ℕ) (p : ChirpWord × ChirpWord) : ChirpWord × ChirpWord :=
  (p.1.row j, p.2.row j)

/-- Horner evaluation of the combined layers uses the original step and input scale. -/
def pairFold (qs : List (ChirpWord × ChirpWord)) (i : ℕ) (h x y : ℤ) : ℤ :=
  qs.foldl (fun acc p => chirpStep (chirpDot (p.1.read i) (p.2.read i) x y) h acc) 0

/-- Use the combined words for both the two diagonal strips and the individual checks. -/
def pairGroup (qs : List (ChirpWord × ChirpWord)) (u v : ChirpWord) (G t r : ℕ) : Bool :=
  let j := (64 + r) % 128
  let a := pairProject j qs (chirpWeights G r)
  (chirpStrip (a.1 + a.2) && chirpStrip (a.1 - a.2)) ||
    (List.range 32).all fun i ↦
      chirpDiagonalSlot a i ||
        chirpBelow
          (pairFold (qs.map (pairRow j)) i ((↑(32 * r + i) : ℤ) - 2048) ((u.row j).read i)
            ((v.row j).read i))
          t

/-- Verify the packed additions once and reuse them in every row. -/
def ChirpSource.pairCheck (p : ChirpSource) (G t : ℕ) : Bool :=
  let ps := p.terms.map p.layer
  let u : ChirpWord := ⟨p.cosWord, 2 * 2 ^ 80⟩
  let v : ChirpWord := ⟨p.sinWord, 2 * 2 ^ 80⟩
  let qs := ps.map ChirpLayer.reducePair
  ps.all ChirpLayer.pairSafe && (List.range 128).all fun r ↦ pairGroup qs u v G t r

/-- Reading an entire row from the page gives the same packed integer as a second
window followed by a full-width slice. -/
private theorem page_slice_eq (p : ChirpWord) (j : ℕ) : p.pageSlice j = (p.row j).slice 0 32 := by
  rw [ChirpWord.pageSlice, ChirpWord.row, ChirpWord.slice_eq, ChirpWord.slice_eq]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.zero_add, ChirpWord.window_read _ _ (Finset.mem_range.mp hi)]

/-- Local coordinates correspond to indices below 4096 on a valid row. -/
private theorem reduced_row_read (p : ChirpLayer) (hp : p.pairSafe = true) {j i : ℕ} (hj : j < 128)
    (hi : i < 32) :
    (p.reducePair.1.row j).read i = (p.ac.row j).read i - (p.bd.row j).read i ∧
      (p.reducePair.2.row j).read i = (p.ad.row j).read i + (p.bc.row j).read i := by
  have ht : 32 * j + i < 4096 := by linarith only [hi, hj]
  simp only [ChirpWord.row_read _ _ hi]
  exact p.reduce_read hp ht

/-- The two page slices reproduce the difference and sum of the original four slices. -/
private theorem reduced_row_slice (p : ChirpLayer) (hp : p.pairSafe = true) {j : ℕ} (hj : j < 128) :
    p.reducePair.1.pageSlice j = (p.ac.row j).slice 0 32 - (p.bd.row j).slice 0 32 ∧
      p.reducePair.2.pageSlice j = (p.ad.row j).slice 0 32 + (p.bc.row j).slice 0 32 := by
  simp only [page_slice_eq, ChirpWord.slice_eq, Analysis.signedMesh, Nat.zero_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(reduced_row_read p hp hj (Finset.mem_range.mp hi)).1, sub_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(reduced_row_read p hp hj (Finset.mem_range.mp hi)).2, add_mul]

/-- The projection ignores layers of weight zero and agrees with the original zip and fold. -/
private theorem pair_project_eq {ps : List ChirpLayer} (hp : ps.all ChirpLayer.pairSafe = true)
    {j : ℕ} (hj : j < 128) (ws : List ℤ) :
    pairProject j (ps.map ChirpLayer.reducePair) ws =
      chirpProject (ps.map (ChirpLayer.row j)) ws 0 := by
  induction ps generalizing ws with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at hp
    cases ws with
    | nil => rfl
    | cons w ws =>
      obtain ⟨ha, hb⟩ := reduced_row_slice p hp.1 hj
      specialize ih hp.2 ws
      unfold chirpProject at ih
      simp only [List.map_cons, pairProject, ih, ha, hb, chirpProject, List.zip_cons_cons,
        List.foldr_cons, ChirpLayer.row]
      split
      · rename_i hw
        rw [beq_iff_eq.mp hw, zero_mul, zero_mul, zero_add, zero_add]
      · rfl

/-- Any individual point of a verified row gives the original Horner value, including
its integer rounding at each stage. -/
private theorem pair_fold_eq {ps : List ChirpLayer} (hp : ps.all ChirpLayer.pairSafe = true)
    {j i : ℕ} (hj : j < 128) (hi : i < 32) (h x y : ℤ) :
    pairFold ((ps.map ChirpLayer.reducePair).map (pairRow j)) i h x y =
      chirpFold (ps.map (ChirpLayer.row j)) i h x y := by
  unfold pairFold chirpFold
  generalize (0 : ℤ) = z
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨ha, hb⟩ := reduced_row_read p hp.1 hj hi
    simp only [List.map_cons, List.foldl_cons, pairRow, ChirpLayer.row, ChirpLayer.read, ha, hb]
    exact ih hp.2 _

/-- Replacing four products by the two combined words preserves the full strip
and digit tests, including all samples that need individual evaluation. -/
private theorem pair_group_eq {ps : List ChirpLayer} (hp : ps.all ChirpLayer.pairSafe = true)
    (u v : ChirpWord) (G t r : ℕ) :
    pairGroup (ps.map ChirpLayer.reducePair) u v G t r = windowGroup ps u v G t r := by
  have hj : (64 + r) % 128 < 128 := Nat.mod_lt _ (by decide)
  simp only [pairGroup, windowGroup, chirpStrips, pair_project_eq hp hj]
  apply congrArg (fun x ↦ _ || x)
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [pair_fold_eq hp hj (List.mem_range.mp hi)]

/-- A successful combined-word test implies the reference window test. The digit
checks are internal to the verifier and add no assumptions on the convolution. -/
theorem ChirpSource.window_of_pair {p : ChirpSource} {G t : ℕ} (h : p.pairCheck G t = true) :
    p.windowCheck G t = true := by
  obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
  simp only [pair_group_eq hp] at ht
  exact ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
