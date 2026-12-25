/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerCache
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpPacking
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerBand
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts

/-! # Checking blocks with two signed products per column -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {p : Fin m → ChirpColumn} {v : ℕ → ℕ} {a : Fin m → ℕ}
  {rows : List (List (List (Fin m)))} {n : ℕ} {l : Fin 4096 → List (Fin m)}

/-- Enumeration of a bin without repetitions turns its list fold into
the signed channel specification after rebasing. -/
private theorem packed_power_total_eq (he : ∀ i, v (a i) = (p i).powerTerms) (k : Fin 4096)
    (ids : List (Fin m)) (hn : ids.Nodup) (hi : ∀ i, i ∈ ids ↔ (p i).freq = k) :
    packedPowerTotal v (ids.map a) = (powerBin p k).rebase := by
  have hu : (Finset.univ.filter fun i ↦ (p i).freq = k) = ids.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hi]
  simp only [packedPowerTotal, powerBin, hu, List.sum_toFinset _ hn, List.toFinset_card_of_nodup hn,
    List.length_map, List.sum_eq_foldr, List.foldr_map, he]

/-- Evaluate the row permutation for abstract functions. The proof only
uses the grouping, leaving the arithmetic of the verifier unevaluated. -/
private theorem map_power_order {N : ℕ} (ids : Fin N → List (Fin m))
    (hr : rows.flatten ++ List.replicate n [] = List.ofFn ids) (f : List ℕ → ℕ) (w : Fin N → ℕ)
    (e : ℕ) (h0 : f [] = e) (ht : ∀ k, f ((ids k).map a) = w k) :
    ((recordRows rows a).map (List.map f)).flatten ++ List.replicate n e = List.ofFn w := by
  have h := congrArg (List.map (f ∘ List.map a)) hr
  have hu : (f ∘ List.map a) ∘ ids = w := funext ht
  have he : (f ∘ List.map a) [] = e := h0
  rw [List.map_append, List.map_replicate, List.map_ofFn, hu, he] at h
  rw [← List.map_flatten, recordRows, ← List.map_flatten, List.map_map]
  exact h

/-- Correctness of individual record evaluations and the frequency scan
suffices for the full row layout, including the final empty suffix. -/
theorem FrequencyRows.power_layout (hr : FrequencyRows rows n l)
    (hl : frequencyCheck (fun i ↦ (p i).freq) l = true) (he : ∀ i, v (a i) = (p i).powerTerms) :
    RowLayout (packedPowerRows v (recordRows rows a)) n (powerBin p) := by
  obtain ⟨hn, hi⟩ := frequency_check_sound hl
  constructor
  · intro row h
    obtain ⟨r, hh, rfl⟩ := List.mem_map.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
    rw [List.length_map, List.length_map, hr.width t ht]
  · exact
      map_power_order l hr.order (packedPowerTotal v) (fun k ↦ (powerBin p k).rebase) _ rfl
        (fun k ↦ packed_power_total_eq he k _ (hn k) (hi k))

/-- A checked row source gives a full phase block once the records
supply the two products for each column of the certified partition. -/
theorem chirp_block_of_power_rows {g : Fin m → ℝ} {u h : ℝ} {c d : Fin 4096 → ℤ} {G t : ℕ}
    (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i) (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428)
    (hs : ChirpStarts g u h p c d) (hr : FrequencyRows rows n l)
    (hl : frequencyCheck (fun i ↦ (p i).freq) l = true) (he : ∀ i, v (a i) = (p i).powerTerms)
    (hc :
      (sourceFromRows (packedPowerRows v (recordRows rows a)) n (Analysis.shiftPack (2 * 2 ^ 80) c)
              (Analysis.shiftPack (2 * 2 ^ 80) d)).check
          G t =
        true) :
    ChirpBlock g u h G t := by
  have hw : ∑ i, ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 7.428 :=
    (Finset.sum_le_sum fun i _ ↦ wave_mass (hg i) _).trans hu
  have hi (i : Fin m) : ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 8 :=
    ((Finset.single_le_sum (fun l _ ↦ norm_nonneg (2 * phaseWave (g l) (u + 2048 * h)))
              (Finset.mem_univ i)).trans
          hw).trans
      (by norm_num only)
  have hz := fun i ↦ residual_of_digit (hs.size i) (hs.residual i)
  have ht := chirp_inputs_of_powers p hm hw hz hs.kernel hs.start hs.residual
  have hf (k : Fin 4096) : (powerBin p k).fits := by
    intro j hj
    rw [power_bin_read p hm hi hz hs.start hs.residual j hj k]
    exact ⟨ht.realBound j hj k, ht.imagBound j hj k⟩
  rw [(hr.power_layout hl he).source hf c d,
    power_bins_eq p c d hm hi hz hs.start hs.residual] at hc
  exact chirp_block_of_powers hm hg hu hs hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
