/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpUpdate
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpChecks
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts

/-! # Verified row packing for the phase grid -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {g : Fin m → ℝ} {u h : ℝ} {p : Fin m → ChirpColumn} {c d : Fin 4096 → ℤ}

/-- The starting accuracy and total mass imply the capacity bound
needed to translate each of the 22 fields simultaneously. -/
theorem ChirpStarts.bin_fits (hs : ChirpStarts g u h p c d) (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) (k : Fin 4096) : (columnBin p k).fits := by
  have hw : ∑ i, ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 7.428 :=
    (Finset.sum_le_sum fun i _ ↦ wave_mass (hg i) _).trans hu
  have hz := fun i ↦ residual_of_digit (hs.size i) (hs.residual i)
  have he := chirp_inputs_of_starts p hm hw hz hs.kernel hs.start hs.residual
  have hi (i : Fin m) : ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 8 :=
    ((Finset.single_le_sum (fun l _ ↦ norm_nonneg (2 * phaseWave (g l) (u + 2048 * h)))
              (Finset.mem_univ i)).trans
          hw).trans
      (by norm_num only)
  have hc : ColumnBounds p := fun i ↦
    column_coeff_bounds (p i) (hi i) (hz i) (hs.start i) (hs.residual i)
  intro j hj
  rw [column_bin_read p hm hc
      (fun i ↦ column_series_of_start (p i) (hi i) (hz i) (hs.start i) (hs.residual i) (hs.size i))
      j hj k]
  exact ⟨he.realBound j hj k, he.imagBound j hj k⟩

/-- The row check is sufficient for the original block once the
frequency scan and starting bounds have been verified. -/
theorem ChirpStarts.row_check (hs : ChirpStarts g u h p c d) (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) {G t n : ℕ} {l : Fin 4096 → List (Fin m)}
    {rows : List (List (List ℕ))} {decode : ℕ → ℕ × ℕ × ℕ}
    (hl : frequencyCheck (fun i ↦ (p i).freq) l = true)
    (hr : RecordLayout decode rows n (fun j ↦ (l j).map fun i ↦ (p i).shifted))
    (hc :
      (sourceFromRecords decode rows n (Analysis.shiftPack (2 * 2 ^ 80) c)
              (Analysis.shiftPack (2 * 2 ^ 80) d)).check
          G t =
        true) :
    GroupedCheck p c d G t := by
  obtain ⟨hn, he⟩ := frequency_check_sound hl
  apply GroupedCheck.of_scan l hl
  have hf (j : Fin 4096) : (columnFold ((l j).map fun i ↦ (p i).shifted)).fits := by
    rw [column_fold_eq p j _ (hn j) (he j)]
    exact hs.bin_fits hm hg hu j
  rw [hr.source hf c d] at hc
  exact hc

/-- Any encoding that decodes correctly on individual columns also
does so after grouping, including every zero-length bin. -/
theorem FrequencyRows.layout {rows : List (List (List (Fin m)))} {n : ℕ}
    {l : Fin 4096 → List (Fin m)} (hr : FrequencyRows rows n l) (decode : ℕ → ℕ × ℕ × ℕ)
    (v : Fin m → ℕ) (w : Fin m → ℕ × ℕ × ℕ) (he : ∀ i, decode (v i) = w i) :
    RecordLayout decode (recordRows rows v) n (fun j ↦ (l j).map w) := by
  constructor
  · intro row h
    obtain ⟨r, hh, rfl⟩ := List.mem_map.mp h
    rw [List.length_map, hr.width _ hh]
  · have ht := congrArg (List.map (List.map w)) hr.order
    rw [List.map_append, List.map_replicate, List.map_nil, List.map_ofFn] at ht
    rw [recordRows, ← List.map_flatten, List.map_map]
    have hu : List.map decode ∘ List.map v = List.map w := by
      funext xs
      simp only [Function.comp_apply, List.map_map, show decode ∘ v = w from funext he]
    rw [hu]
    exact ht

/-- The initial record decodes to the original translated column. -/
theorem first_record_eq (v : ChirpColumn) (hv : ColumnFits v.start) :
    readInitial (firstRecord v) = v.shifted := by
  exact read_initial_eq _ (shifted_lt hv.1) (shifted_lt hv.2)

/-- Every later record decodes to the updated translated triple. -/
theorem step_record_eq (v : ChirpColumn) (q : ℤ × ℤ) (hv : ColumnFits v.start) (hq : ColumnFits q) :
    readRotation (stepRecord v q) = stepTriple v q := by
  exact read_rotation_eq _ (shifted_lt hv.1) (shifted_lt hv.2) (shifted_lt hq.1) (shifted_lt hq.2)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
