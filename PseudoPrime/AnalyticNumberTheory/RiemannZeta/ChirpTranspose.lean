/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpTotals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSource

/-! # Transposing grouped Taylor data into convolution inputs -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Read the eleven signed pairs in each frequency bin, and use the
ordinary transform layout with one word per degree and component. -/
def chirpFromBins (b : Fin 4096 → ColumnTotal) (c d : Fin 4096 → ℤ) : ChirpSource :=
  chirpSource (fun j k ↦ ((b k).read j).1) (fun j k ↦ ((b k).read j).2) c d

/-- Reading only degrees zero through ten suffices to determine all 24
words, including the two shared inverse chirp words. -/
theorem chirp_from_bins_eq {m : ℕ} (p : Fin m → ChirpColumn) (c d : Fin 4096 → ℤ)
    {b : Fin 4096 → ColumnTotal}
    (h : ∀ j < 11, ∀ k, (b k).read j = (chirpChannel p Prod.fst j k, chirpChannel p Prod.snd j k)) :
    chirpFromBins b c d = chirpFromColumns p c d := by
  unfold chirpFromBins chirpFromColumns chirpSource
  refine congrArg (ChirpSource.mk _ _) (List.map_congr_left fun i _ ↦ ?_)
  have hj : 10 - i < 11 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  simp only [h _ hj]

/-- Under the starting precision and size hypotheses, summing packed
columns by frequency and transposing their fields produces exactly the
source used by the analytic block theorem. -/
theorem chirp_bins_of_starts {m : ℕ} (p : Fin m → ChirpColumn) (c d : Fin 4096 → ℤ)
    {w z : Fin m → ℂ} (hm : m ≤ 5500) (hw : ∀ i, ‖w i‖ ≤ 8) (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (hp : ∀ i, ‖chirpDecode (p i).start - w i * meshChirp (p i).freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ∀ i, ‖chirpDecode (0, (p i).delta) - z i‖ ≤ 1 / 2 ^ 80)
    (hd : ∀ i, 10000 * |(p i).delta| ≤ 15708 * 2 ^ 80) :
    chirpFromBins (columnBin p) c d = chirpFromColumns p c d := by
  have hc : ColumnBounds p := fun i ↦ column_coeff_bounds (p i) (hw i) (hz i) (hp i) (hr i)
  refine chirp_from_bins_eq p c d (column_bin_read p hm hc ?_)
  exact fun i ↦ column_series_of_start (p i) (hw i) (hz i) (hp i) (hr i) (hd i)

/-- Nonnegative data for one column, in real, imaginary and residual order.
All three coordinates use the same translation. -/
def ChirpColumn.shifted (p : ChirpColumn) : ℕ × ℕ × ℕ :=
  ((p.start.1 + columnBias).toNat, (p.start.2 + columnBias).toNat, (p.delta + columnBias).toNat)

/-- Evaluate just the columns in one bin. The input length gives the
number of translations to remove after summing the packed words. -/
def columnFold (l : List (ℕ × ℕ × ℕ)) : ColumnTotal :=
  ⟨l.foldr (fun v s ↦ columnSeries v.1 v.2.1 v.2.2 0 10 + s) 0, l.length⟩

/-- A list enumerating exactly the indices at frequency k, without
duplicates, yields the prescribed total in a single traversal. -/
theorem column_fold_eq {m : ℕ} (p : Fin m → ChirpColumn) (k : Fin 4096) (l : List (Fin m))
    (hn : l.Nodup) (hm : ∀ i, i ∈ l ↔ (p i).freq = k) :
    columnFold (l.map fun i ↦ (p i).shifted) = columnBin p k := by
  have he : (Finset.univ.filter fun i ↦ (p i).freq = k) = l.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hm]
  simp only [columnFold, columnBin, he, List.sum_toFinset _ hn, List.toFinset_card_of_nodup hn,
    List.length_map, List.sum_eq_foldr, List.foldr_map, ChirpColumn.shifted]

/-- A single scan suffices when the columns are listed in frequency
order. Concatenation must recover the original enumeration exactly,
and each listed column must have its assigned frequency. -/
def frequencyCheck {m N : ℕ} (f : Fin m → Fin N) (l : Fin N → List (Fin m)) : Bool :=
  let ks := List.finRange N
  ((ks.map l).flatten == List.finRange m) && ks.all fun k ↦ (l k).all fun i ↦ f i == k

/-- A successful scan certifies uniqueness and both directions of
membership, even for empty bins and repeated frequencies. -/
theorem frequency_check_sound {m N : ℕ} {f : Fin m → Fin N} {l : Fin N → List (Fin m)}
    (h : frequencyCheck f l = true) : (∀ k, (l k).Nodup) ∧ (∀ k i, i ∈ l k ↔ f i = k) := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  have he := eq_of_beq ha
  have hf (k : Fin N) (i : Fin m) (hi : i ∈ l k) : f i = k :=
    eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hb k (List.mem_finRange k)) i hi)
  have hn := List.nodup_finRange m
  rw [← he] at hn
  refine
    ⟨fun k ↦ (List.nodup_flatten.mp hn).1 _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩),
      fun k i ↦ ⟨hf k i, fun hi ↦ ?_⟩⟩
  have hm := List.mem_finRange i
  rw [← he] at hm
  obtain ⟨t, ht, hit⟩ := List.mem_flatten.mp hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  exact (hf j i hit).symm.trans hi ▸ hit

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
