/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm

/-! # A cubic-prefix certificate for the refined spline norm -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first positive sample belonging to a certified cubic piece. -/
private def firstSample (k : Fin 511) : ℕ :=
  if k.val = 0 then 1 else 128 * (k.val + 1) + 1

/-- The last sample in the same piece, inclusive. -/
private def lastSample (k : Fin 511) : ℕ :=
  128 * (k.val + 2)

/-- The first sample precedes the last in every piece. -/
private theorem first_sample_lt_last (k : Fin 511) : firstSample k < lastSample k := by
  unfold firstSample lastSample
  split <;> linarith only [Nat.zero_le k.val]

/-- All certified samples lie within the prefix ending at index 65536. -/
private theorem last_sample_le (k : Fin 511) : lastSample k ≤ 65536 := by
  unfold lastSample
  have hk := Nat.le_of_lt_succ k.isLt
  linarith only [hk]

/-- The exact local coordinate in units of knot spacing. -/
private def localCoord (k : Fin 511) (i : ℕ) : ℚ :=
  (2 * (i : ℚ) - 1) / 256 - k.val

/-- The integer sample interval selects the same cubic piece at each index. -/
private theorem index_eq_of_samples (k : Fin 511) {i : ℕ} (hlo : firstSample k ≤ i)
    (hhi : i ≤ lastSample k) : refinedCubicPieceIndex i = k.val := by
  rw [refined_cubic_index_of_prefix (hhi.trans (last_sample_le k))]
  by_cases hk : k.val = 0
  · have hi : i ≤ 256 := hhi.trans_eq (by simp only [lastSample, hk])
    have hq : (i + 127) / 128 < 3 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by linarith only [hi])
    exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hq)).trans hk.symm
  · have hl : 128 * (k.val + 1) + 1 ≤ i := by simpa only [firstSample, ite_eq_right hk] using hlo
    have hq : (i + 127) / 128 = k.val + 2 :=
      Nat.div_eq_of_lt_le (by linarith only [hl])
        (by
          dsimp only [lastSample] at hhi
          linarith only [hhi])
    rw [hq, Nat.add_sub_cancel_right]

/-- Bounds for the cubic on the first-to-last sample interval of the piece. -/
private def controlRow (k : Fin 511) : ℚ × ℚ × ℚ × ℚ :=
  refinedCubicControls k.val (localCoord k (firstSample k)) (localCoord k (lastSample k))

/-- One integer height lower bound for the common-sign part of a row,
with half a unit reserved for rounding. -/
private def rowHeight (k : Fin 511) : ℤ :=
  let r := controlRow k
  let lo := min r.1 (min r.2.1 (min r.2.2.1 r.2.2.2))
  let hi := max r.1 (max r.2.1 (max r.2.2.1 r.2.2.2))
  max 0 ⌊max lo (-hi) - 1 / 2⌋

/-- All sample cells wholly inside a single piece. -/
private def rowCells (k : Fin 511) : Finset ℕ :=
  Finset.Ico (firstSample k) (lastSample k)

/-- The rows are disjoint because membership determines the cubic piece. -/
private theorem row_cells_disjoint :
    (↑(Finset.univ : Finset (Fin 511)) : Set (Fin 511)).PairwiseDisjoint rowCells := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro i ha hb
  have h₁ := Finset.mem_Ico.mp ha
  have h₂ := Finset.mem_Ico.mp hb
  exact
    hab
      (Fin.ext
        ((index_eq_of_samples a h₁.1 h₁.2.le).symm.trans (index_eq_of_samples b h₂.1 h₂.2.le)))

/-- The disjoint union of certified cells is contained in the trial prefix. -/
private theorem row_cells_subset : Finset.univ.biUnion rowCells ⊆ Finset.range 65536 := by
  apply Finset.biUnion_subset.mpr
  intro k _ i hk
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le (last_sample_le k))

/-- The height bound uses one sign throughout the row, or contributes zero. -/
private theorem row_height_checked (k : Fin 511) :
    let r := controlRow k
    let l := (rowHeight k : ℚ) + 1 / 2
    rowHeight k = 0 ∨
      (l ≤ r.1 ∧ l ≤ r.2.1 ∧ l ≤ r.2.2.1 ∧ l ≤ r.2.2.2) ∨
      (r.1 ≤ -l ∧ r.2.1 ≤ -l ∧ r.2.2.1 ≤ -l ∧ r.2.2.2 ≤ -l) := by
  let r := controlRow k
  let lo := min r.1 (min r.2.1 (min r.2.2.1 r.2.2.2))
  let hi := max r.1 (max r.2.1 (max r.2.2.1 r.2.2.2))
  by_cases hz : rowHeight k = 0
  · exact Or.inl hz
  have hfloor : 0 ≤ ⌊max lo (-hi) - 1 / 2⌋ := le_of_not_gt (fun h ↦ hz (max_eq_left h.le))
  have hrow : rowHeight k = ⌊max lo (-hi) - 1 / 2⌋ := max_eq_right hfloor
  have h := (le_sub_iff_add_le).mp (Int.floor_le (max lo (-hi) - 1 / 2))
  rw [← hrow] at h
  rcases le_total lo (-hi) with hneg | hpos
  · rw [max_eq_right hneg] at h
    have hh : hi ≤ -((rowHeight k : ℚ) + 1 / 2) := by linarith only [h]
    exact
      Or.inr
        (Or.inr
          ⟨(le_max_left _ _).trans hh, (le_max_left _ _).trans ((le_max_right _ _).trans hh),
            (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh)),
            (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh))⟩)
  · rw [max_eq_left hpos] at h
    exact
      Or.inr
        (Or.inl
          ⟨h.trans (min_le_left _ _), h.trans ((min_le_right _ _).trans (min_le_left _ _)),
            h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
            h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩)

/-- Energy credit for each numbered row, extended by zero after the last row. -/
private def rowEnergyNat (k : ℕ) : ℤ :=
  if h : k < 511 then
    ((lastSample ⟨k, h⟩ - firstSample ⟨k, h⟩ : ℕ) : ℤ) * (3 * rowHeight ⟨k, h⟩ ^ 2)
  else 0

/-- Exact energy total after checking the first 16 cubic pieces. -/
private theorem row_energy_to_16 :
    (∑ k ∈ Finset.range 16, rowEnergyNat k) = 12070901449950221433258 := by decide +kernel

/-- Exact energy total after checking the first 32 cubic pieces. -/
private theorem row_energy_to_32 :
    (∑ k ∈ Finset.range 32, rowEnergyNat k) = 21818014267256605473108 := by
  rw [show (32 : ℕ) = 16 + 16 from rfl, Finset.sum_range_add, row_energy_to_16]
  decide +kernel

/-- Exact energy total after checking the first 48 cubic pieces. -/
private theorem row_energy_to_48 :
    (∑ k ∈ Finset.range 48, rowEnergyNat k) = 48190628146816721483430 := by
  rw [show (48 : ℕ) = 32 + 16 from rfl, Finset.sum_range_add, row_energy_to_32]
  decide +kernel

/-- Exact energy total after checking the first 64 cubic pieces. -/
private theorem row_energy_to_64 :
    (∑ k ∈ Finset.range 64, rowEnergyNat k) = 244671760582896502385340 := by
  rw [show (64 : ℕ) = 48 + 16 from rfl, Finset.sum_range_add, row_energy_to_48]
  decide +kernel

/-- Exact energy total after checking the first 80 cubic pieces. -/
private theorem row_energy_to_80 :
    (∑ k ∈ Finset.range 80, rowEnergyNat k) = 2621681649266567360580087 := by
  rw [show (80 : ℕ) = 64 + 16 from rfl, Finset.sum_range_add, row_energy_to_64]
  decide +kernel

/-- Exact energy total after checking the first 96 cubic pieces. -/
private theorem row_energy_to_96 :
    (∑ k ∈ Finset.range 96, rowEnergyNat k) = 32574900474434837120446659 := by
  rw [show (96 : ℕ) = 80 + 16 from rfl, Finset.sum_range_add, row_energy_to_80]
  decide +kernel

/-- Exact energy total after checking the first 112 cubic pieces. -/
private theorem row_energy_to_112 :
    (∑ k ∈ Finset.range 112, rowEnergyNat k) = 129175502137252824951568992 := by
  rw [show (112 : ℕ) = 96 + 16 from rfl, Finset.sum_range_add, row_energy_to_96]
  decide +kernel

/-- Exact energy total after checking the first 128 cubic pieces. -/
private theorem row_energy_to_128 :
    (∑ k ∈ Finset.range 128, rowEnergyNat k) = 16674138326934300412253953509 := by
  rw [show (128 : ℕ) = 112 + 16 from rfl, Finset.sum_range_add, row_energy_to_112]
  decide +kernel

/-- Exact energy total after checking the first 144 cubic pieces. -/
private theorem row_energy_to_144 :
    (∑ k ∈ Finset.range 144, rowEnergyNat k) = 98714038109372611470414074568 := by
  rw [show (144 : ℕ) = 128 + 16 from rfl, Finset.sum_range_add, row_energy_to_128]
  decide +kernel

/-- Exact energy total after checking the first 160 cubic pieces. -/
private theorem row_energy_to_160 :
    (∑ k ∈ Finset.range 160, rowEnergyNat k) = 711980621155631448851052635805 := by
  rw [show (160 : ℕ) = 144 + 16 from rfl, Finset.sum_range_add, row_energy_to_144]
  decide +kernel

/-- Exact energy total after checking the first 176 cubic pieces. -/
private theorem row_energy_to_176 :
    (∑ k ∈ Finset.range 176, rowEnergyNat k) = 12763215043051035652801891438014 := by
  rw [show (176 : ℕ) = 160 + 16 from rfl, Finset.sum_range_add, row_energy_to_160]
  decide +kernel

/-- Exact energy total after checking the first 192 cubic pieces. -/
private theorem row_energy_to_192 :
    (∑ k ∈ Finset.range 192, rowEnergyNat k) = 203480349188599804681189594068348 := by
  rw [show (192 : ℕ) = 176 + 16 from rfl, Finset.sum_range_add, row_energy_to_176]
  decide +kernel

/-- Exact energy total after checking the first 208 cubic pieces. -/
private theorem row_energy_to_208 :
    (∑ k ∈ Finset.range 208, rowEnergyNat k) = 959471338904237728069985277512433 := by
  rw [show (208 : ℕ) = 192 + 16 from rfl, Finset.sum_range_add, row_energy_to_192]
  decide +kernel

/-- Exact energy total after checking the first 224 cubic pieces. -/
private theorem row_energy_to_224 :
    (∑ k ∈ Finset.range 224, rowEnergyNat k) = 2589745400406335862449937918248409 := by
  rw [show (224 : ℕ) = 208 + 16 from rfl, Finset.sum_range_add, row_energy_to_208]
  decide +kernel

/-- Exact energy total after checking the first 240 cubic pieces. -/
private theorem row_energy_to_240 :
    (∑ k ∈ Finset.range 240, rowEnergyNat k) = 5261864880689799684628542808033272 := by
  rw [show (240 : ℕ) = 224 + 16 from rfl, Finset.sum_range_add, row_energy_to_224]
  decide +kernel

/-- Exact energy total after checking the first 256 cubic pieces. -/
private theorem row_energy_to_256 :
    (∑ k ∈ Finset.range 256, rowEnergyNat k) = 9029944461475628218742246033330187 := by
  rw [show (256 : ℕ) = 240 + 16 from rfl, Finset.sum_range_add, row_energy_to_240]
  decide +kernel

/-- Exact energy total after checking the first 272 cubic pieces. -/
private theorem row_energy_to_272 :
    (∑ k ∈ Finset.range 272, rowEnergyNat k) = 13799398536996247451513696609245365 := by
  rw [show (272 : ℕ) = 256 + 16 from rfl, Finset.sum_range_add, row_energy_to_256]
  decide +kernel

/-- Exact energy total after checking the first 288 cubic pieces. -/
private theorem row_energy_to_288 :
    (∑ k ∈ Finset.range 288, rowEnergyNat k) = 19344393237217520441517160032439797 := by
  rw [show (288 : ℕ) = 272 + 16 from rfl, Finset.sum_range_add, row_energy_to_272]
  decide +kernel

/-- Exact energy total after checking the first 304 cubic pieces. -/
private theorem row_energy_to_304 :
    (∑ k ∈ Finset.range 304, rowEnergyNat k) = 25337271743806957277871813050926950 := by
  rw [show (304 : ℕ) = 288 + 16 from rfl, Finset.sum_range_add, row_energy_to_288]
  decide +kernel

/-- Exact energy total after checking the first 320 cubic pieces. -/
private theorem row_energy_to_320 :
    (∑ k ∈ Finset.range 320, rowEnergyNat k) = 31382895408570651473118399380186448 := by
  rw [show (320 : ℕ) = 304 + 16 from rfl, Finset.sum_range_add, row_energy_to_304]
  decide +kernel

/-- Exact energy total after checking the first 336 cubic pieces. -/
private theorem row_energy_to_336 :
    (∑ k ∈ Finset.range 336, rowEnergyNat k) = 37062952943880979702841254079830710 := by
  rw [show (336 : ℕ) = 320 + 16 from rfl, Finset.sum_range_add, row_energy_to_320]
  decide +kernel

/-- Exact energy total after checking the first 352 cubic pieces. -/
private theorem row_energy_to_352 :
    (∑ k ∈ Finset.range 352, rowEnergyNat k) = 42036950003535181393994931425198790 := by
  rw [show (352 : ℕ) = 336 + 16 from rfl, Finset.sum_range_add, row_energy_to_336]
  decide +kernel

/-- Exact energy total after checking the first 368 cubic pieces. -/
private theorem row_energy_to_368 :
    (∑ k ∈ Finset.range 368, rowEnergyNat k) = 46166170762110732602851521270565740 := by
  rw [show (368 : ℕ) = 352 + 16 from rfl, Finset.sum_range_add, row_energy_to_352]
  decide +kernel

/-- Exact energy total after checking the first 384 cubic pieces. -/
private theorem row_energy_to_384 :
    (∑ k ∈ Finset.range 384, rowEnergyNat k) = 49531491683747489971429692589858572 := by
  rw [show (384 : ℕ) = 368 + 16 from rfl, Finset.sum_range_add, row_energy_to_368]
  decide +kernel

/-- Exact energy total after checking the first 400 cubic pieces. -/
private theorem row_energy_to_400 :
    (∑ k ∈ Finset.range 400, rowEnergyNat k) = 52285348153800589785558836964992214 := by
  rw [show (400 : ℕ) = 384 + 16 from rfl, Finset.sum_range_add, row_energy_to_384]
  decide +kernel

/-- Exact energy total after checking the first 416 cubic pieces. -/
private theorem row_energy_to_416 :
    (∑ k ∈ Finset.range 416, rowEnergyNat k) = 54541508490057502437906436706188710 := by
  rw [show (416 : ℕ) = 400 + 16 from rfl, Finset.sum_range_add, row_energy_to_400]
  decide +kernel

/-- Exact energy total after checking the first 432 cubic pieces. -/
private theorem row_energy_to_432 :
    (∑ k ∈ Finset.range 432, rowEnergyNat k) = 56388791341084313289084195694939119 := by
  rw [show (432 : ℕ) = 416 + 16 from rfl, Finset.sum_range_add, row_energy_to_416]
  decide +kernel

/-- Exact energy total after checking the first 448 cubic pieces. -/
private theorem row_energy_to_448 :
    (∑ k ∈ Finset.range 448, rowEnergyNat k) = 57901277116758471736608952465535955 := by
  rw [show (448 : ℕ) = 432 + 16 from rfl, Finset.sum_range_add, row_energy_to_432]
  decide +kernel

/-- Exact energy total after checking the first 464 cubic pieces. -/
private theorem row_energy_to_464 :
    (∑ k ∈ Finset.range 464, rowEnergyNat k) = 59139607476848077187673793926840552 := by
  rw [show (464 : ℕ) = 448 + 16 from rfl, Finset.sum_range_add, row_energy_to_448]
  decide +kernel

/-- Exact energy total after checking the first 480 cubic pieces. -/
private theorem row_energy_to_480 :
    (∑ k ∈ Finset.range 480, rowEnergyNat k) = 60153468816744112483450568852068788 := by
  rw [show (480 : ℕ) = 464 + 16 from rfl, Finset.sum_range_add, row_energy_to_464]
  decide +kernel

/-- Exact energy total after checking the first 496 cubic pieces. -/
private theorem row_energy_to_496 :
    (∑ k ∈ Finset.range 496, rowEnergyNat k) = 60983548683206979206683334870100012 := by
  rw [show (496 : ℕ) = 480 + 16 from rfl, Finset.sum_range_add, row_energy_to_480]
  decide +kernel

/-- Exact energy total after checking the first 511 cubic pieces. -/
private theorem row_energy_to_511 :
    (∑ k ∈ Finset.range 511, rowEnergyNat k) = 61624550071386806621050754968978254 := by
  rw [show (511 : ℕ) = 496 + 15 from rfl, Finset.sum_range_add, row_energy_to_496]
  decide +kernel

/-- The row energies suffice for a norm lower bound of two. -/
private theorem row_energy_checked :
    2 * (3 * 10240 * (10 ^ 15 : ℤ) ^ 2) ≤
      ∑ k : Fin 511, ((lastSample k - firstSample k : ℕ) : ℤ) * (3 * rowHeight k ^ 2) := by
  have he : (∑ k : Fin 511, rowEnergyNat k.val) = ∑ k ∈ Finset.range 511, rowEnergyNat k :=
    Fin.sum_univ_eq_sum_range rowEnergyNat 511
  have hf :
    (∑ k : Fin 511, ((lastSample k - firstSample k : ℕ) : ℤ) * (3 * rowHeight k ^ 2)) =
      ∑ k : Fin 511, rowEnergyNat k.val := by
    exact Finset.sum_congr rfl (fun k _ ↦ by simp only [rowEnergyNat, dite_eq_left k.isLt])
  rw [hf, he, row_energy_to_511]
  decide +kernel

/-- Exact rational evaluation over a row lies between its extreme controls. -/
private theorem row_sample_bounds (k : Fin 511) {i : ℕ} (hlo : firstSample k ≤ i)
    (hhi : i ≤ lastSample k) :
    let r := controlRow k
    min r.1 (min r.2.1 (min r.2.2.1 r.2.2.2)) ≤ refinedCubicValue i ∧
      refinedCubicValue i ≤ max r.1 (max r.2.1 (max r.2.2.1 r.2.2.2)) := by
  let r := controlRow k
  have hab : (firstSample k : ℚ) < lastSample k := Nat.cast_lt.mpr (first_sample_lt_last k)
  have ha : (firstSample k : ℚ) ≤ i := Nat.cast_le.mpr hlo
  have hb : (i : ℚ) ≤ lastSample k := Nat.cast_le.mpr hhi
  rw [refined_cubic_value_eq_piece, index_eq_of_samples k hlo hhi]
  change _ ≤ refinedCubicPiece k.val (localCoord k i) ∧ refinedCubicPiece k.val (localCoord k i) ≤ _
  have hu : localCoord k (firstSample k) < localCoord k (lastSample k) := by
    dsimp only [localCoord]
    linarith only [hab]
  have hu' : localCoord k (firstSample k) ≤ localCoord k i := by
    dsimp only [localCoord]
    linarith only [ha]
  have hv' : localCoord k i ≤ localCoord k (lastSample k) := by
    dsimp only [localCoord]
    linarith only [hb]
  exact
    refined_cubic_piece_bounds hu hu' hv'
      ⟨⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩,
        ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Every certified row cell contributes its certified minimum energy. -/
private theorem row_cell_energy (k : Fin 511) {i : ℕ} (hi : i ∈ rowCells k) :
    3 * rowHeight k ^ 2 ≤
      refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
        refinedSplineSample (i + 1) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
  have hp : 0 < firstSample k := by
    unfold firstSample
    split
    · decide
    · exact Nat.succ_pos _
  have hnext : i + 1 ≤ lastSample k := Nat.succ_le_of_lt hhi
  have ha := row_sample_bounds k hlo hhi.le
  have hb := row_sample_bounds k (hlo.trans (Nat.le_succ _)) hnext
  rcases row_height_checked k with hzero | hpos | hneg
  · rw [hzero, zero_pow two_ne_zero, mul_zero]
    exact cell_energy_nonneg (refinedSplineSample i) (refinedSplineSample (i + 1))
  · have hL := le_min hpos.1 (le_min hpos.2.1 (le_min hpos.2.2.1 hpos.2.2.2))
    exact
      refined_cell_energy_ge_of_cubic (hp.trans_le hlo)
        (hnext.trans ((last_sample_le k).trans (by decide))) (le_max_left _ _)
        (Or.inl ⟨hL.trans ha.1, hL.trans hb.1⟩)
  · have hL := max_le hneg.1 (max_le hneg.2.1 (max_le hneg.2.2.1 hneg.2.2.2))
    exact
      refined_cell_energy_ge_of_cubic (hp.trans_le hlo)
        (hnext.trans ((last_sample_le k).trans (by decide))) (le_max_left _ _)
        (Or.inr ⟨by linarith only [ha.2, hL], by linarith only [hb.2, hL]⟩)

/-- The refined spline has square norm at least two. The kernel checks
only 511 cubic-piece bounds and their weighted sum. No sample from the
rounded exponential decay region is needed for this lower bound. -/
theorem refined_spline_norm_ge_two : 2 ≤ ∫ u : ℝ, refinedSplineLinear u ^ 2 := by
  let energy (i : ℕ) : ℤ :=
    refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
      refinedSplineSample (i + 1) ^ 2
  have hrows :
    (∑ k : Fin 511, ((lastSample k - firstSample k : ℕ) : ℤ) * (3 * rowHeight k ^ 2)) ≤
      ∑ i ∈ Finset.univ.biUnion rowCells, energy i := by
    rw [Finset.sum_biUnion row_cells_disjoint]
    apply Finset.sum_le_sum
    intro k _
    rw [← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i hi ↦ row_cell_energy k hi)
  have hfull :
    (∑ i ∈ Finset.univ.biUnion rowCells, energy i) ≤ ∑ i ∈ Finset.range 65536, energy i :=
    Finset.sum_le_sum_of_subset_of_nonneg row_cells_subset
      (fun i _ _ ↦ cell_energy_nonneg (refinedSplineSample i) (refinedSplineSample (i + 1)))
  apply refined_spline_norm_ge_of_prefix (m := 65536) (by decide)
  apply (le_div_iff₀ (by norm_num only)).mpr
  have h :
    (↑(2 * (3 * 10240 * (10 ^ 15 : ℤ) ^ 2) : ℤ) : ℝ) ≤
      (↑(∑ i ∈ Finset.range 65536, energy i : ℤ) : ℝ) :=
    Int.cast_le.mpr (row_energy_checked.trans (hrows.trans hfull))
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, energy] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
