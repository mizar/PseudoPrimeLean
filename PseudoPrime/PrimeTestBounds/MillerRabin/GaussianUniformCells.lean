/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197LateWitness
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff

/-! # Uniform Gaussian witnesses on the compressed cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join two adjacent intervals by assigning the shared endpoint to the left proof.
Both sides supply the same rejecting-prime bound. -/
private theorem uniform_cells_join {n : ℕ} {X a c : ℝ} (b : ℝ)
    (left : a < Real.log n → Real.log n ≤ b → HasRejectingPrime n X)
    (right : b < Real.log n → Real.log n ≤ c → HasRejectingPrime n X) (hl : a < Real.log n)
    (hu : Real.log n ≤ c) : HasRejectingPrime n X := by
  rcases le_or_gt (Real.log n) b with h | h
  · exact left hl h
  · exact right h hu

section

variable {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
  (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
  (hcell :
    ∀ i : Fin 166,
      gaussianCompressedLeft i < Real.log n → (gaussianCompressedScale i * Real.log n / 2) ^ 2 ≤ X)

include hn ho hu hGRH hcell

/-- Use the certified witness for cell 3 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_3 (hl : 2657 / 4 < Real.log n) (hr : Real.log n ≤ 2659 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_first_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 3 ?_)
  change ((2657 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 4 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_4 (hl : 2659 / 4 < Real.log n) (hr : Real.log n ≤ 2661 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_second_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 4 ?_)
  change ((2659 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 5 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_5 (hl : 2661 / 4 < Real.log n) (hr : Real.log n ≤ 2665 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_third_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 5 ?_)
  change ((2661 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 6 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_6 (hl : 2665 / 4 < Real.log n) (hr : Real.log n ≤ 2669 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_fourth_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 6 ?_)
  change ((2665 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 7 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_7 (hl : 2669 / 4 < Real.log n) (hr : Real.log n ≤ 2671 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell5_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 7 ?_)
  change ((2669 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 8 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_8 (hl : 2671 / 4 < Real.log n) (hr : Real.log n ≤ 2675 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell6_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 8 ?_)
  change ((2671 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 9 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_9 (hl : 2675 / 4 < Real.log n) (hr : Real.log n ≤ 2679 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell7_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 9 ?_)
  change ((2675 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 10 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_10 (hl : 2679 / 4 < Real.log n) (hr : Real.log n ≤ 2683 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell8_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 10 ?_)
  change ((2679 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 11 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_11 (hl : 2683 / 4 < Real.log n) (hr : Real.log n ≤ 2685 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell9_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 11 ?_)
  change ((2683 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 12 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_12 (hl : 2685 / 4 < Real.log n) (hr : Real.log n ≤ 2686 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell10_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 12 ?_)
  change ((2685 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 13 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_13 (hl : 2686 / 4 < Real.log n) (hr : Real.log n ≤ 672) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell11_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 13 ?_)
  change ((1343 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  linarith only [hl]

/-- Use the certified witness for cell 14 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_14 (hl : 672 < Real.log n) (hr : Real.log n ≤ 673) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell12_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 14 ?_)
  change ((672 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 15 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_15 (hl : 673 < Real.log n) (hr : Real.log n ≤ 1347 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell13_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 15 ?_)
  change ((673 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 16 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_16 (hl : 1347 / 2 < Real.log n) (hr : Real.log n ≤ 674) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell14_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 16 ?_)
  change ((1347 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 17 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_17 (hl : 674 < Real.log n) (hr : Real.log n ≤ 1349 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell15_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 17 ?_)
  change ((674 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 18 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_18 (hl : 1349 / 2 < Real.log n) (hr : Real.log n ≤ 1351 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell16_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 18 ?_)
  change ((1349 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 19 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_19 (hl : 1351 / 2 < Real.log n) (hr : Real.log n ≤ 676) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell17_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 19 ?_)
  change ((1351 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 20 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_20 (hl : 676 < Real.log n) (hr : Real.log n ≤ 2705 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell18_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 20 ?_)
  change ((676 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 21 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_21 (hl : 2705 / 4 < Real.log n) (hr : Real.log n ≤ 1353 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell19_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 21 ?_)
  change ((2705 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 22 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_22 (hl : 1353 / 2 < Real.log n) (hr : Real.log n ≤ 677) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell20_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 22 ?_)
  change ((1353 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 23 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_23 (hl : 677 < Real.log n) (hr : Real.log n ≤ 1355 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell21_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 23 ?_)
  change ((677 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 24 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_24 (hl : 1355 / 2 < Real.log n) (hr : Real.log n ≤ 678) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell22_witness hn ho hu hGRH ⟨by linarith only [hl], hr⟩
  refine HasRejectingPrime.mono hw (hcell 24 ?_)
  change ((1355 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 25 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_25 (hl : 678 < Real.log n) (hr : Real.log n ≤ 1357 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell23_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 25 ?_)
  change ((678 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 26 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_26 (hl : 1357 / 2 < Real.log n) (hr : Real.log n ≤ 2715 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell24_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 26 ?_)
  change ((1357 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 27 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_27 (hl : 2715 / 4 < Real.log n) (hr : Real.log n ≤ 679) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell25_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 27 ?_)
  change ((2715 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 28 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_28 (hl : 679 < Real.log n) (hr : Real.log n ≤ 5433 / 8) :
    HasRejectingPrime n X := by
  have hcut :=
    hcell 28
      (by
        change ((679 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl)
  rcases le_or_gt (Real.log n) 679.011 with hm | hm
  · exact HasRejectingPrime.mono (gaussian_k197_cell26_left_witness hn ho hu hGRH ⟨hl.le, hm⟩) hcut
  · exact HasRejectingPrime.mono (gaussian_k197_cell26_right_witness hn ho hu hGRH ⟨hm.le, hr⟩) hcut

/-- Use the certified witness for cell 29 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_29 (hl : 5433 / 8 < Real.log n) (hr : Real.log n ≤ 2717 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell27_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 29 ?_)
  change ((5433 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 30 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_30 (hl : 2717 / 4 < Real.log n) (hr : Real.log n ≤ 1359 / 2) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell28_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 30 ?_)
  change ((2717 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 31 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_31 (hl : 1359 / 2 < Real.log n) (hr : Real.log n ≤ 5437 / 8) :
    HasRejectingPrime n X := by
  have hcut :=
    hcell 31
      (by
        change ((1359 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
        simpa only [Nat.cast_ofNat] using hl)
  rcases le_or_gt (Real.log n) 679.52 with hm | hm
  · exact HasRejectingPrime.mono (gaussian_k197_cell29_left_witness hn ho hu hGRH ⟨hl.le, hm⟩) hcut
  · exact HasRejectingPrime.mono (gaussian_k197_cell29_right_witness hn ho hu hGRH ⟨hm.le, hr⟩) hcut

/-- Use the certified witness for cell 32 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_32 (hl : 5437 / 8 < Real.log n) (hr : Real.log n ≤ 2719 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell30_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 32 ?_)
  change ((5437 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 33 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_33 (hl : 2719 / 4 < Real.log n) (hr : Real.log n ≤ 2723 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell31_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 33 ?_)
  change ((2719 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 34 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_34 (hl : 2723 / 4 < Real.log n) (hr : Real.log n ≤ 2727 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell32_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 34 ?_)
  change ((2723 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 3 through 34 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_3_34 (hl : 2657 / 4 < Real.log n) (hr : Real.log n ≤ 2727 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (1351 / 2)
      (uniform_cells_join (2683 / 4)
        (uniform_cells_join (2669 / 4)
          (uniform_cells_join (2661 / 4)
            (uniform_cells_join (2659 / 4) (uniform_cell_3 hn ho hu hGRH hcell)
              (uniform_cell_4 hn ho hu hGRH hcell))
            (uniform_cells_join (2665 / 4) (uniform_cell_5 hn ho hu hGRH hcell)
              (uniform_cell_6 hn ho hu hGRH hcell)))
          (uniform_cells_join (2675 / 4)
            (uniform_cells_join (2671 / 4) (uniform_cell_7 hn ho hu hGRH hcell)
              (uniform_cell_8 hn ho hu hGRH hcell))
            (uniform_cells_join (2679 / 4) (uniform_cell_9 hn ho hu hGRH hcell)
              (uniform_cell_10 hn ho hu hGRH hcell))))
        (uniform_cells_join (673)
          (uniform_cells_join (2686 / 4)
            (uniform_cells_join (2685 / 4) (uniform_cell_11 hn ho hu hGRH hcell)
              (uniform_cell_12 hn ho hu hGRH hcell))
            (uniform_cells_join (672) (uniform_cell_13 hn ho hu hGRH hcell)
              (uniform_cell_14 hn ho hu hGRH hcell)))
          (uniform_cells_join (674)
            (uniform_cells_join (1347 / 2) (uniform_cell_15 hn ho hu hGRH hcell)
              (uniform_cell_16 hn ho hu hGRH hcell))
            (uniform_cells_join (1349 / 2) (uniform_cell_17 hn ho hu hGRH hcell)
              (uniform_cell_18 hn ho hu hGRH hcell)))))
      (uniform_cells_join (2715 / 4)
        (uniform_cells_join (677)
          (uniform_cells_join (2705 / 4)
            (uniform_cells_join (676) (uniform_cell_19 hn ho hu hGRH hcell)
              (uniform_cell_20 hn ho hu hGRH hcell))
            (uniform_cells_join (1353 / 2) (uniform_cell_21 hn ho hu hGRH hcell)
              (uniform_cell_22 hn ho hu hGRH hcell)))
          (uniform_cells_join (678)
            (uniform_cells_join (1355 / 2) (uniform_cell_23 hn ho hu hGRH hcell)
              (uniform_cell_24 hn ho hu hGRH hcell))
            (uniform_cells_join (1357 / 2) (uniform_cell_25 hn ho hu hGRH hcell)
              (uniform_cell_26 hn ho hu hGRH hcell))))
        (uniform_cells_join (1359 / 2)
          (uniform_cells_join (5433 / 8)
            (uniform_cells_join (679) (uniform_cell_27 hn ho hu hGRH hcell)
              (uniform_cell_28 hn ho hu hGRH hcell))
            (uniform_cells_join (2717 / 4) (uniform_cell_29 hn ho hu hGRH hcell)
              (uniform_cell_30 hn ho hu hGRH hcell)))
          (uniform_cells_join (2719 / 4)
            (uniform_cells_join (5437 / 8) (uniform_cell_31 hn ho hu hGRH hcell)
              (uniform_cell_32 hn ho hu hGRH hcell))
            (uniform_cells_join (2723 / 4) (uniform_cell_33 hn ho hu hGRH hcell)
              (uniform_cell_34 hn ho hu hGRH hcell)))))
      hl hr

/-- Use the certified witness for cell 35 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_35 (hl : 2727 / 4 < Real.log n) (hr : Real.log n ≤ 2729 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell33_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 35 ?_)
  change ((2727 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 36 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_36 (hl : 2729 / 4 < Real.log n) (hr : Real.log n ≤ 2731 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell34_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 36 ?_)
  change ((2729 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 37 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_37 (hl : 2731 / 4 < Real.log n) (hr : Real.log n ≤ 2735 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell35_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 37 ?_)
  change ((2731 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 38 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_38 (hl : 2735 / 4 < Real.log n) (hr : Real.log n ≤ 2739 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell36_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 38 ?_)
  change ((2735 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 39 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_39 (hl : 2739 / 4 < Real.log n) (hr : Real.log n ≤ 2743 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell37_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 39 ?_)
  change ((2739 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 40 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_40 (hl : 2743 / 4 < Real.log n) (hr : Real.log n ≤ 2747 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell38_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 40 ?_)
  change ((2743 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 41 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_41 (hl : 2747 / 4 < Real.log n) (hr : Real.log n ≤ 2751 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell39_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 41 ?_)
  change ((2747 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 42 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_42 (hl : 2751 / 4 < Real.log n) (hr : Real.log n ≤ 2755 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell40_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 42 ?_)
  change ((2751 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 43 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_43 (hl : 2755 / 4 < Real.log n) (hr : Real.log n ≤ 2759 / 4) :
    HasRejectingPrime n X := by
  have hcut :=
    hcell 43
      (by
        change ((2755 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
        simpa only [Nat.cast_ofNat] using hl)
  rcases le_or_gt (Real.log n) 688.804 with hm | hm
  · exact HasRejectingPrime.mono (gaussian_k197_cell41_left_witness hn ho hu hGRH ⟨hl.le, hm⟩) hcut
  · exact HasRejectingPrime.mono (gaussian_k197_cell41_right_witness hn ho hu hGRH ⟨hm.le, hr⟩) hcut

/-- Use the certified witness for cell 44 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_44 (hl : 2759 / 4 < Real.log n) (hr : Real.log n ≤ 690) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell42_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 44 ?_)
  change ((2759 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 45 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_45 (hl : 690 < Real.log n) (hr : Real.log n ≤ 5521 / 8) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell43_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 45 ?_)
  change ((690 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hl

/-- Use the certified witness for cell 46 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_46 (hl : 5521 / 8 < Real.log n) (hr : Real.log n ≤ 2761 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell44_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 46 ?_)
  change ((5521 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 47 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_47 (hl : 2761 / 4 < Real.log n) (hr : Real.log n ≤ 2763 / 4) :
    HasRejectingPrime n X := by
  have hcut :=
    hcell 47
      (by
        change ((2761 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
        simpa only [Nat.cast_ofNat] using hl)
  rcases le_or_gt (Real.log n) 690.399 with hm | hm
  · exact HasRejectingPrime.mono (gaussian_k197_cell45_left_witness hn ho hu hGRH ⟨hl.le, hm⟩) hcut
  · exact HasRejectingPrime.mono (gaussian_k197_cell45_right_witness hn ho hu hGRH ⟨hm.le, hr⟩) hcut

/-- Use the certified witness for cell 48 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_48 (hl : 2763 / 4 < Real.log n) (hr : Real.log n ≤ 2767 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell46_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 48 ?_)
  change ((2763 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 49 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_49 (hl : 2767 / 4 < Real.log n) (hr : Real.log n ≤ 2771 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell47_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 49 ?_)
  change ((2767 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 50 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_50 (hl : 2771 / 4 < Real.log n) (hr : Real.log n ≤ 2773 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell48_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 50 ?_)
  change ((2771 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 51 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_51 (hl : 2773 / 4 < Real.log n) (hr : Real.log n ≤ 2775 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell49_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 51 ?_)
  change ((2773 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 52 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_52 (hl : 2775 / 4 < Real.log n) (hr : Real.log n ≤ 2779 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell50_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 52 ?_)
  change ((2775 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 53 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_53 (hl : 2779 / 4 < Real.log n) (hr : Real.log n ≤ 2783 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell51_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 53 ?_)
  change ((2779 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 54 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_54 (hl : 2783 / 4 < Real.log n) (hr : Real.log n ≤ 2791 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell52_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 54 ?_)
  change ((2783 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 55 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_55 (hl : 2791 / 4 < Real.log n) (hr : Real.log n ≤ 2799 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell53_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 55 ?_)
  change ((2791 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 56 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_56 (hl : 2799 / 4 < Real.log n) (hr : Real.log n ≤ 2807 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell54_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 56 ?_)
  change ((2799 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 57 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_57 (hl : 2807 / 4 < Real.log n) (hr : Real.log n ≤ 2815 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell55_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 57 ?_)
  change ((2807 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 58 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_58 (hl : 2815 / 4 < Real.log n) (hr : Real.log n ≤ 2823 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell56_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 58 ?_)
  change ((2815 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 59 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_59 (hl : 2823 / 4 < Real.log n) (hr : Real.log n ≤ 2839 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell57_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 59 ?_)
  change ((2823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 60 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_60 (hl : 2839 / 4 < Real.log n) (hr : Real.log n ≤ 2847 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell58_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 60 ?_)
  change ((2839 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 61 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_61 (hl : 2847 / 4 < Real.log n) (hr : Real.log n ≤ 2855 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell59_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 61 ?_)
  change ((2847 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 62 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_62 (hl : 2855 / 4 < Real.log n) (hr : Real.log n ≤ 2863 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell60_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 62 ?_)
  change ((2855 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 63 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_63 (hl : 2863 / 4 < Real.log n) (hr : Real.log n ≤ 2879 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell61_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 63 ?_)
  change ((2863 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 64 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_64 (hl : 2879 / 4 < Real.log n) (hr : Real.log n ≤ 2895 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell62_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 64 ?_)
  change ((2879 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 65 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_65 (hl : 2895 / 4 < Real.log n) (hr : Real.log n ≤ 2911 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell63_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 65 ?_)
  change ((2895 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 66 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_66 (hl : 2911 / 4 < Real.log n) (hr : Real.log n ≤ 2927 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell64_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 66 ?_)
  change ((2911 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 35 through 66 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_35_66 (hl : 2727 / 4 < Real.log n) (hr : Real.log n ≤ 2927 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (2773 / 4)
      (uniform_cells_join (2755 / 4)
        (uniform_cells_join (2739 / 4)
          (uniform_cells_join (2731 / 4)
            (uniform_cells_join (2729 / 4) (uniform_cell_35 hn ho hu hGRH hcell)
              (uniform_cell_36 hn ho hu hGRH hcell))
            (uniform_cells_join (2735 / 4) (uniform_cell_37 hn ho hu hGRH hcell)
              (uniform_cell_38 hn ho hu hGRH hcell)))
          (uniform_cells_join (2747 / 4)
            (uniform_cells_join (2743 / 4) (uniform_cell_39 hn ho hu hGRH hcell)
              (uniform_cell_40 hn ho hu hGRH hcell))
            (uniform_cells_join (2751 / 4) (uniform_cell_41 hn ho hu hGRH hcell)
              (uniform_cell_42 hn ho hu hGRH hcell))))
        (uniform_cells_join (2761 / 4)
          (uniform_cells_join (690)
            (uniform_cells_join (2759 / 4) (uniform_cell_43 hn ho hu hGRH hcell)
              (uniform_cell_44 hn ho hu hGRH hcell))
            (uniform_cells_join (5521 / 8) (uniform_cell_45 hn ho hu hGRH hcell)
              (uniform_cell_46 hn ho hu hGRH hcell)))
          (uniform_cells_join (2767 / 4)
            (uniform_cells_join (2763 / 4) (uniform_cell_47 hn ho hu hGRH hcell)
              (uniform_cell_48 hn ho hu hGRH hcell))
            (uniform_cells_join (2771 / 4) (uniform_cell_49 hn ho hu hGRH hcell)
              (uniform_cell_50 hn ho hu hGRH hcell)))))
      (uniform_cells_join (2823 / 4)
        (uniform_cells_join (2791 / 4)
          (uniform_cells_join (2779 / 4)
            (uniform_cells_join (2775 / 4) (uniform_cell_51 hn ho hu hGRH hcell)
              (uniform_cell_52 hn ho hu hGRH hcell))
            (uniform_cells_join (2783 / 4) (uniform_cell_53 hn ho hu hGRH hcell)
              (uniform_cell_54 hn ho hu hGRH hcell)))
          (uniform_cells_join (2807 / 4)
            (uniform_cells_join (2799 / 4) (uniform_cell_55 hn ho hu hGRH hcell)
              (uniform_cell_56 hn ho hu hGRH hcell))
            (uniform_cells_join (2815 / 4) (uniform_cell_57 hn ho hu hGRH hcell)
              (uniform_cell_58 hn ho hu hGRH hcell))))
        (uniform_cells_join (2863 / 4)
          (uniform_cells_join (2847 / 4)
            (uniform_cells_join (2839 / 4) (uniform_cell_59 hn ho hu hGRH hcell)
              (uniform_cell_60 hn ho hu hGRH hcell))
            (uniform_cells_join (2855 / 4) (uniform_cell_61 hn ho hu hGRH hcell)
              (uniform_cell_62 hn ho hu hGRH hcell)))
          (uniform_cells_join (2895 / 4)
            (uniform_cells_join (2879 / 4) (uniform_cell_63 hn ho hu hGRH hcell)
              (uniform_cell_64 hn ho hu hGRH hcell))
            (uniform_cells_join (2911 / 4) (uniform_cell_65 hn ho hu hGRH hcell)
              (uniform_cell_66 hn ho hu hGRH hcell)))))
      hl hr

/-- Use the certified witness for cell 67 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_67 (hl : 2927 / 4 < Real.log n) (hr : Real.log n ≤ 2943 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell65_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 67 ?_)
  change ((2927 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 68 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_68 (hl : 2943 / 4 < Real.log n) (hr : Real.log n ≤ 2959 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell66_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 68 ?_)
  change ((2943 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 69 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_69 (hl : 2959 / 4 < Real.log n) (hr : Real.log n ≤ 2975 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell67_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 69 ?_)
  change ((2959 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 70 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_70 (hl : 2975 / 4 < Real.log n) (hr : Real.log n ≤ 2991 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell68_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 70 ?_)
  change ((2975 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 71 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_71 (hl : 2991 / 4 < Real.log n) (hr : Real.log n ≤ 3007 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell69_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 71 ?_)
  change ((2991 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 72 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_72 (hl : 3007 / 4 < Real.log n) (hr : Real.log n ≤ 3023 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell70_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 72 ?_)
  change ((3007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 73 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_73 (hl : 3023 / 4 < Real.log n) (hr : Real.log n ≤ 3039 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell71_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 73 ?_)
  change ((3023 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 74 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_74 (hl : 3039 / 4 < Real.log n) (hr : Real.log n ≤ 3055 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell72_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 74 ?_)
  change ((3039 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 75 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_75 (hl : 3055 / 4 < Real.log n) (hr : Real.log n ≤ 3071 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell73_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 75 ?_)
  change ((3055 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 76 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_76 (hl : 3071 / 4 < Real.log n) (hr : Real.log n ≤ 3087 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell74_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 76 ?_)
  change ((3071 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 77 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_77 (hl : 3087 / 4 < Real.log n) (hr : Real.log n ≤ 3103 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell75_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 77 ?_)
  change ((3087 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 78 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_78 (hl : 3103 / 4 < Real.log n) (hr : Real.log n ≤ 3135 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell76_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 78 ?_)
  change ((3103 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 79 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_79 (hl : 3135 / 4 < Real.log n) (hr : Real.log n ≤ 3167 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell77_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 79 ?_)
  change ((3135 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 80 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_80 (hl : 3167 / 4 < Real.log n) (hr : Real.log n ≤ 3199 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell78_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 80 ?_)
  change ((3167 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 81 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_81 (hl : 3199 / 4 < Real.log n) (hr : Real.log n ≤ 3231 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell79_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 81 ?_)
  change ((3199 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 82 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_82 (hl : 3231 / 4 < Real.log n) (hr : Real.log n ≤ 3247 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell80_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 82 ?_)
  change ((3231 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 83 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_83 (hl : 3247 / 4 < Real.log n) (hr : Real.log n ≤ 3263 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell81_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 83 ?_)
  change ((3247 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 84 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_84 (hl : 3263 / 4 < Real.log n) (hr : Real.log n ≤ 3279 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell82_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 84 ?_)
  change ((3263 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 85 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_85 (hl : 3279 / 4 < Real.log n) (hr : Real.log n ≤ 3295 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell83_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 85 ?_)
  change ((3279 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 86 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_86 (hl : 3295 / 4 < Real.log n) (hr : Real.log n ≤ 3311 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell84_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 86 ?_)
  change ((3295 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 87 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_87 (hl : 3311 / 4 < Real.log n) (hr : Real.log n ≤ 3327 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell85_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 87 ?_)
  change ((3311 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 88 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_88 (hl : 3327 / 4 < Real.log n) (hr : Real.log n ≤ 3343 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell86_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 88 ?_)
  change ((3327 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 89 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_89 (hl : 3343 / 4 < Real.log n) (hr : Real.log n ≤ 3359 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell87_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 89 ?_)
  change ((3343 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 90 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_90 (hl : 3359 / 4 < Real.log n) (hr : Real.log n ≤ 3375 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell88_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 90 ?_)
  change ((3359 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 91 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_91 (hl : 3375 / 4 < Real.log n) (hr : Real.log n ≤ 3407 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell89_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 91 ?_)
  change ((3375 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 92 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_92 (hl : 3407 / 4 < Real.log n) (hr : Real.log n ≤ 3439 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell90_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 92 ?_)
  change ((3407 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 93 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_93 (hl : 3439 / 4 < Real.log n) (hr : Real.log n ≤ 3471 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell91_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 93 ?_)
  change ((3439 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 94 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_94 (hl : 3471 / 4 < Real.log n) (hr : Real.log n ≤ 3503 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell92_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 94 ?_)
  change ((3471 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 95 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_95 (hl : 3503 / 4 < Real.log n) (hr : Real.log n ≤ 3535 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell93_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 95 ?_)
  change ((3503 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 96 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_96 (hl : 3535 / 4 < Real.log n) (hr : Real.log n ≤ 3567 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell94_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 96 ?_)
  change ((3535 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 97 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_97 (hl : 3567 / 4 < Real.log n) (hr : Real.log n ≤ 3599 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell95_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 97 ?_)
  change ((3567 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 98 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_98 (hl : 3599 / 4 < Real.log n) (hr : Real.log n ≤ 3631 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell96_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 98 ?_)
  change ((3599 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 67 through 98 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_67_98 (hl : 2927 / 4 < Real.log n) (hr : Real.log n ≤ 3631 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (3247 / 4)
      (uniform_cells_join (3055 / 4)
        (uniform_cells_join (2991 / 4)
          (uniform_cells_join (2959 / 4)
            (uniform_cells_join (2943 / 4) (uniform_cell_67 hn ho hu hGRH hcell)
              (uniform_cell_68 hn ho hu hGRH hcell))
            (uniform_cells_join (2975 / 4) (uniform_cell_69 hn ho hu hGRH hcell)
              (uniform_cell_70 hn ho hu hGRH hcell)))
          (uniform_cells_join (3023 / 4)
            (uniform_cells_join (3007 / 4) (uniform_cell_71 hn ho hu hGRH hcell)
              (uniform_cell_72 hn ho hu hGRH hcell))
            (uniform_cells_join (3039 / 4) (uniform_cell_73 hn ho hu hGRH hcell)
              (uniform_cell_74 hn ho hu hGRH hcell))))
        (uniform_cells_join (3135 / 4)
          (uniform_cells_join (3087 / 4)
            (uniform_cells_join (3071 / 4) (uniform_cell_75 hn ho hu hGRH hcell)
              (uniform_cell_76 hn ho hu hGRH hcell))
            (uniform_cells_join (3103 / 4) (uniform_cell_77 hn ho hu hGRH hcell)
              (uniform_cell_78 hn ho hu hGRH hcell)))
          (uniform_cells_join (3199 / 4)
            (uniform_cells_join (3167 / 4) (uniform_cell_79 hn ho hu hGRH hcell)
              (uniform_cell_80 hn ho hu hGRH hcell))
            (uniform_cells_join (3231 / 4) (uniform_cell_81 hn ho hu hGRH hcell)
              (uniform_cell_82 hn ho hu hGRH hcell)))))
      (uniform_cells_join (3375 / 4)
        (uniform_cells_join (3311 / 4)
          (uniform_cells_join (3279 / 4)
            (uniform_cells_join (3263 / 4) (uniform_cell_83 hn ho hu hGRH hcell)
              (uniform_cell_84 hn ho hu hGRH hcell))
            (uniform_cells_join (3295 / 4) (uniform_cell_85 hn ho hu hGRH hcell)
              (uniform_cell_86 hn ho hu hGRH hcell)))
          (uniform_cells_join (3343 / 4)
            (uniform_cells_join (3327 / 4) (uniform_cell_87 hn ho hu hGRH hcell)
              (uniform_cell_88 hn ho hu hGRH hcell))
            (uniform_cells_join (3359 / 4) (uniform_cell_89 hn ho hu hGRH hcell)
              (uniform_cell_90 hn ho hu hGRH hcell))))
        (uniform_cells_join (3503 / 4)
          (uniform_cells_join (3439 / 4)
            (uniform_cells_join (3407 / 4) (uniform_cell_91 hn ho hu hGRH hcell)
              (uniform_cell_92 hn ho hu hGRH hcell))
            (uniform_cells_join (3471 / 4) (uniform_cell_93 hn ho hu hGRH hcell)
              (uniform_cell_94 hn ho hu hGRH hcell)))
          (uniform_cells_join (3567 / 4)
            (uniform_cells_join (3535 / 4) (uniform_cell_95 hn ho hu hGRH hcell)
              (uniform_cell_96 hn ho hu hGRH hcell))
            (uniform_cells_join (3599 / 4) (uniform_cell_97 hn ho hu hGRH hcell)
              (uniform_cell_98 hn ho hu hGRH hcell)))))
      hl hr

/-- Use the certified witness for cell 99 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_99 (hl : 3631 / 4 < Real.log n) (hr : Real.log n ≤ 3663 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell97_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 99 ?_)
  change ((3631 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 100 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_100 (hl : 3663 / 4 < Real.log n) (hr : Real.log n ≤ 3695 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell98_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 100 ?_)
  change ((3663 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 101 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_101 (hl : 3695 / 4 < Real.log n) (hr : Real.log n ≤ 3727 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell99_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 101 ?_)
  change ((3695 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 102 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_102 (hl : 3727 / 4 < Real.log n) (hr : Real.log n ≤ 3791 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell100_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 102 ?_)
  change ((3727 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 103 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_103 (hl : 3791 / 4 < Real.log n) (hr : Real.log n ≤ 3823 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell101_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 103 ?_)
  change ((3791 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 104 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_104 (hl : 3823 / 4 < Real.log n) (hr : Real.log n ≤ 3855 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell102_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 104 ?_)
  change ((3823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 105 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_105 (hl : 3855 / 4 < Real.log n) (hr : Real.log n ≤ 3919 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell103_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 105 ?_)
  change ((3855 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 106 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_106 (hl : 3919 / 4 < Real.log n) (hr : Real.log n ≤ 3983 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell104_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 106 ?_)
  change ((3919 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 107 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_107 (hl : 3983 / 4 < Real.log n) (hr : Real.log n ≤ 4047 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell105_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 107 ?_)
  change ((3983 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 108 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_108 (hl : 4047 / 4 < Real.log n) (hr : Real.log n ≤ 4111 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell106_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 108 ?_)
  change ((4047 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 109 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_109 (hl : 4111 / 4 < Real.log n) (hr : Real.log n ≤ 4175 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell107_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 109 ?_)
  change ((4111 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 110 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_110 (hl : 4175 / 4 < Real.log n) (hr : Real.log n ≤ 4239 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell108_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 110 ?_)
  change ((4175 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 111 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_111 (hl : 4239 / 4 < Real.log n) (hr : Real.log n ≤ 4303 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell109_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 111 ?_)
  change ((4239 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 112 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_112 (hl : 4303 / 4 < Real.log n) (hr : Real.log n ≤ 4367 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell110_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 112 ?_)
  change ((4303 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 113 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_113 (hl : 4367 / 4 < Real.log n) (hr : Real.log n ≤ 4431 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell111_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 113 ?_)
  change ((4367 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 114 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_114 (hl : 4431 / 4 < Real.log n) (hr : Real.log n ≤ 4495 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell112_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 114 ?_)
  change ((4431 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 115 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_115 (hl : 4495 / 4 < Real.log n) (hr : Real.log n ≤ 4623 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell113_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 115 ?_)
  change ((4495 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 116 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_116 (hl : 4623 / 4 < Real.log n) (hr : Real.log n ≤ 4751 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell114_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 116 ?_)
  change ((4623 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 117 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_117 (hl : 4751 / 4 < Real.log n) (hr : Real.log n ≤ 4815 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell115_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 117 ?_)
  change ((4751 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 118 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_118 (hl : 4815 / 4 < Real.log n) (hr : Real.log n ≤ 4879 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell116_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 118 ?_)
  change ((4815 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 119 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_119 (hl : 4879 / 4 < Real.log n) (hr : Real.log n ≤ 4943 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell117_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 119 ?_)
  change ((4879 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 120 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_120 (hl : 4943 / 4 < Real.log n) (hr : Real.log n ≤ 5007 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell118_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 120 ?_)
  change ((4943 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 121 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_121 (hl : 5007 / 4 < Real.log n) (hr : Real.log n ≤ 5071 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell119_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 121 ?_)
  change ((5007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 122 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_122 (hl : 5071 / 4 < Real.log n) (hr : Real.log n ≤ 5135 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell120_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 122 ?_)
  change ((5071 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 123 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_123 (hl : 5135 / 4 < Real.log n) (hr : Real.log n ≤ 5199 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell121_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 123 ?_)
  change ((5135 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 124 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_124 (hl : 5199 / 4 < Real.log n) (hr : Real.log n ≤ 5263 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell122_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 124 ?_)
  change ((5199 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 125 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_125 (hl : 5263 / 4 < Real.log n) (hr : Real.log n ≤ 5327 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell123_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 125 ?_)
  change ((5263 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 126 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_126 (hl : 5327 / 4 < Real.log n) (hr : Real.log n ≤ 5391 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell124_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 126 ?_)
  change ((5327 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 127 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_127 (hl : 5391 / 4 < Real.log n) (hr : Real.log n ≤ 5519 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell125_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 127 ?_)
  change ((5391 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 128 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_128 (hl : 5519 / 4 < Real.log n) (hr : Real.log n ≤ 5647 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell126_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 128 ?_)
  change ((5519 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 129 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_129 (hl : 5647 / 4 < Real.log n) (hr : Real.log n ≤ 5775 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell127_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 129 ?_)
  change ((5647 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 130 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_130 (hl : 5775 / 4 < Real.log n) (hr : Real.log n ≤ 5903 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell128_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 130 ?_)
  change ((5775 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 99 through 130 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_99_130 (hl : 3631 / 4 < Real.log n) (hr : Real.log n ≤ 5903 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (4495 / 4)
      (uniform_cells_join (3983 / 4)
        (uniform_cells_join (3791 / 4)
          (uniform_cells_join (3695 / 4)
            (uniform_cells_join (3663 / 4) (uniform_cell_99 hn ho hu hGRH hcell)
              (uniform_cell_100 hn ho hu hGRH hcell))
            (uniform_cells_join (3727 / 4) (uniform_cell_101 hn ho hu hGRH hcell)
              (uniform_cell_102 hn ho hu hGRH hcell)))
          (uniform_cells_join (3855 / 4)
            (uniform_cells_join (3823 / 4) (uniform_cell_103 hn ho hu hGRH hcell)
              (uniform_cell_104 hn ho hu hGRH hcell))
            (uniform_cells_join (3919 / 4) (uniform_cell_105 hn ho hu hGRH hcell)
              (uniform_cell_106 hn ho hu hGRH hcell))))
        (uniform_cells_join (4239 / 4)
          (uniform_cells_join (4111 / 4)
            (uniform_cells_join (4047 / 4) (uniform_cell_107 hn ho hu hGRH hcell)
              (uniform_cell_108 hn ho hu hGRH hcell))
            (uniform_cells_join (4175 / 4) (uniform_cell_109 hn ho hu hGRH hcell)
              (uniform_cell_110 hn ho hu hGRH hcell)))
          (uniform_cells_join (4367 / 4)
            (uniform_cells_join (4303 / 4) (uniform_cell_111 hn ho hu hGRH hcell)
              (uniform_cell_112 hn ho hu hGRH hcell))
            (uniform_cells_join (4431 / 4) (uniform_cell_113 hn ho hu hGRH hcell)
              (uniform_cell_114 hn ho hu hGRH hcell)))))
      (uniform_cells_join (5135 / 4)
        (uniform_cells_join (4879 / 4)
          (uniform_cells_join (4751 / 4)
            (uniform_cells_join (4623 / 4) (uniform_cell_115 hn ho hu hGRH hcell)
              (uniform_cell_116 hn ho hu hGRH hcell))
            (uniform_cells_join (4815 / 4) (uniform_cell_117 hn ho hu hGRH hcell)
              (uniform_cell_118 hn ho hu hGRH hcell)))
          (uniform_cells_join (5007 / 4)
            (uniform_cells_join (4943 / 4) (uniform_cell_119 hn ho hu hGRH hcell)
              (uniform_cell_120 hn ho hu hGRH hcell))
            (uniform_cells_join (5071 / 4) (uniform_cell_121 hn ho hu hGRH hcell)
              (uniform_cell_122 hn ho hu hGRH hcell))))
        (uniform_cells_join (5391 / 4)
          (uniform_cells_join (5263 / 4)
            (uniform_cells_join (5199 / 4) (uniform_cell_123 hn ho hu hGRH hcell)
              (uniform_cell_124 hn ho hu hGRH hcell))
            (uniform_cells_join (5327 / 4) (uniform_cell_125 hn ho hu hGRH hcell)
              (uniform_cell_126 hn ho hu hGRH hcell)))
          (uniform_cells_join (5647 / 4)
            (uniform_cells_join (5519 / 4) (uniform_cell_127 hn ho hu hGRH hcell)
              (uniform_cell_128 hn ho hu hGRH hcell))
            (uniform_cells_join (5775 / 4) (uniform_cell_129 hn ho hu hGRH hcell)
              (uniform_cell_130 hn ho hu hGRH hcell)))))
      hl hr

/-- Use the certified witness for cell 131 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_131 (hl : 5903 / 4 < Real.log n) (hr : Real.log n ≤ 6031 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell129_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 131 ?_)
  change ((5903 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 132 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_132 (hl : 6031 / 4 < Real.log n) (hr : Real.log n ≤ 6159 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell130_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 132 ?_)
  change ((6031 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 133 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_133 (hl : 6159 / 4 < Real.log n) (hr : Real.log n ≤ 6287 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell131_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 133 ?_)
  change ((6159 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 134 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_134 (hl : 6287 / 4 < Real.log n) (hr : Real.log n ≤ 6415 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell132_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 134 ?_)
  change ((6287 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 135 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_135 (hl : 6415 / 4 < Real.log n) (hr : Real.log n ≤ 6543 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell133_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 135 ?_)
  change ((6415 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 136 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_136 (hl : 6543 / 4 < Real.log n) (hr : Real.log n ≤ 6671 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell134_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 136 ?_)
  change ((6543 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 137 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_137 (hl : 6671 / 4 < Real.log n) (hr : Real.log n ≤ 6799 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell135_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 137 ?_)
  change ((6671 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 138 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_138 (hl : 6799 / 4 < Real.log n) (hr : Real.log n ≤ 6927 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell136_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 138 ?_)
  change ((6799 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 139 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_139 (hl : 6927 / 4 < Real.log n) (hr : Real.log n ≤ 7055 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell137_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 139 ?_)
  change ((6927 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 140 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_140 (hl : 7055 / 4 < Real.log n) (hr : Real.log n ≤ 7183 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell138_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 140 ?_)
  change ((7055 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 141 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_141 (hl : 7183 / 4 < Real.log n) (hr : Real.log n ≤ 7311 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell139_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 141 ?_)
  change ((7183 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 142 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_142 (hl : 7311 / 4 < Real.log n) (hr : Real.log n ≤ 7439 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell140_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 142 ?_)
  change ((7311 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 143 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_143 (hl : 7439 / 4 < Real.log n) (hr : Real.log n ≤ 7567 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell141_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 143 ?_)
  change ((7439 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 144 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_144 (hl : 7567 / 4 < Real.log n) (hr : Real.log n ≤ 7695 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell142_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 144 ?_)
  change ((7567 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 145 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_145 (hl : 7695 / 4 < Real.log n) (hr : Real.log n ≤ 7759 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_cell143_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 145 ?_)
  change ((7695 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 146 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_146 (hl : 7759 / 4 < Real.log n) (hr : Real.log n ≤ 7823 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row144_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 146 ?_)
  change ((7759 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 147 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_147 (hl : 7823 / 4 < Real.log n) (hr : Real.log n ≤ 7951 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row145_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 147 ?_)
  change ((7823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 148 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_148 (hl : 7951 / 4 < Real.log n) (hr : Real.log n ≤ 8015 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row146_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 148 ?_)
  change ((7951 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 149 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_149 (hl : 8015 / 4 < Real.log n) (hr : Real.log n ≤ 8079 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row147_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 149 ?_)
  change ((8015 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 150 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_150 (hl : 8079 / 4 < Real.log n) (hr : Real.log n ≤ 8143 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row148_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 150 ?_)
  change ((8079 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 151 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_151 (hl : 8143 / 4 < Real.log n) (hr : Real.log n ≤ 8207 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row149_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 151 ?_)
  change ((8143 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 152 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_152 (hl : 8207 / 4 < Real.log n) (hr : Real.log n ≤ 8271 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row150_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 152 ?_)
  change ((8207 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 153 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_153 (hl : 8271 / 4 < Real.log n) (hr : Real.log n ≤ 8335 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row151_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 153 ?_)
  change ((8271 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 154 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_154 (hl : 8335 / 4 < Real.log n) (hr : Real.log n ≤ 8399 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row152_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 154 ?_)
  change ((8335 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 155 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_155 (hl : 8399 / 4 < Real.log n) (hr : Real.log n ≤ 8527 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row153_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 155 ?_)
  change ((8399 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 156 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_156 (hl : 8527 / 4 < Real.log n) (hr : Real.log n ≤ 8591 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row154_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 156 ?_)
  change ((8527 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 157 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_157 (hl : 8591 / 4 < Real.log n) (hr : Real.log n ≤ 8655 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row155_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 157 ?_)
  change ((8591 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 158 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_158 (hl : 8655 / 4 < Real.log n) (hr : Real.log n ≤ 8719 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row156_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 158 ?_)
  change ((8655 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 159 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_159 (hl : 8719 / 4 < Real.log n) (hr : Real.log n ≤ 8783 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row157_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 159 ?_)
  change ((8719 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 160 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_160 (hl : 8783 / 4 < Real.log n) (hr : Real.log n ≤ 8847 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row158_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 160 ?_)
  change ((8783 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 161 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_161 (hl : 8847 / 4 < Real.log n) (hr : Real.log n ≤ 8911 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row159_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 161 ?_)
  change ((8847 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 162 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_162 (hl : 8911 / 4 < Real.log n) (hr : Real.log n ≤ 8975 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row160_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 162 ?_)
  change ((8911 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 131 through 162 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_131_162 (hl : 5903 / 4 < Real.log n) (hr : Real.log n ≤ 8975 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (7823 / 4)
      (uniform_cells_join (6927 / 4)
        (uniform_cells_join (6415 / 4)
          (uniform_cells_join (6159 / 4)
            (uniform_cells_join (6031 / 4) (uniform_cell_131 hn ho hu hGRH hcell)
              (uniform_cell_132 hn ho hu hGRH hcell))
            (uniform_cells_join (6287 / 4) (uniform_cell_133 hn ho hu hGRH hcell)
              (uniform_cell_134 hn ho hu hGRH hcell)))
          (uniform_cells_join (6671 / 4)
            (uniform_cells_join (6543 / 4) (uniform_cell_135 hn ho hu hGRH hcell)
              (uniform_cell_136 hn ho hu hGRH hcell))
            (uniform_cells_join (6799 / 4) (uniform_cell_137 hn ho hu hGRH hcell)
              (uniform_cell_138 hn ho hu hGRH hcell))))
        (uniform_cells_join (7439 / 4)
          (uniform_cells_join (7183 / 4)
            (uniform_cells_join (7055 / 4) (uniform_cell_139 hn ho hu hGRH hcell)
              (uniform_cell_140 hn ho hu hGRH hcell))
            (uniform_cells_join (7311 / 4) (uniform_cell_141 hn ho hu hGRH hcell)
              (uniform_cell_142 hn ho hu hGRH hcell)))
          (uniform_cells_join (7695 / 4)
            (uniform_cells_join (7567 / 4) (uniform_cell_143 hn ho hu hGRH hcell)
              (uniform_cell_144 hn ho hu hGRH hcell))
            (uniform_cells_join (7759 / 4) (uniform_cell_145 hn ho hu hGRH hcell)
              (uniform_cell_146 hn ho hu hGRH hcell)))))
      (uniform_cells_join (8399 / 4)
        (uniform_cells_join (8143 / 4)
          (uniform_cells_join (8015 / 4)
            (uniform_cells_join (7951 / 4) (uniform_cell_147 hn ho hu hGRH hcell)
              (uniform_cell_148 hn ho hu hGRH hcell))
            (uniform_cells_join (8079 / 4) (uniform_cell_149 hn ho hu hGRH hcell)
              (uniform_cell_150 hn ho hu hGRH hcell)))
          (uniform_cells_join (8271 / 4)
            (uniform_cells_join (8207 / 4) (uniform_cell_151 hn ho hu hGRH hcell)
              (uniform_cell_152 hn ho hu hGRH hcell))
            (uniform_cells_join (8335 / 4) (uniform_cell_153 hn ho hu hGRH hcell)
              (uniform_cell_154 hn ho hu hGRH hcell))))
        (uniform_cells_join (8719 / 4)
          (uniform_cells_join (8591 / 4)
            (uniform_cells_join (8527 / 4) (uniform_cell_155 hn ho hu hGRH hcell)
              (uniform_cell_156 hn ho hu hGRH hcell))
            (uniform_cells_join (8655 / 4) (uniform_cell_157 hn ho hu hGRH hcell)
              (uniform_cell_158 hn ho hu hGRH hcell)))
          (uniform_cells_join (8847 / 4)
            (uniform_cells_join (8783 / 4) (uniform_cell_159 hn ho hu hGRH hcell)
              (uniform_cell_160 hn ho hu hGRH hcell))
            (uniform_cells_join (8911 / 4) (uniform_cell_161 hn ho hu hGRH hcell)
              (uniform_cell_162 hn ho hu hGRH hcell)))))
      hl hr

/-- Use the certified witness for cell 163 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_163 (hl : 8975 / 4 < Real.log n) (hr : Real.log n ≤ 9007 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row161_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 163 ?_)
  change ((8975 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 164 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_164 (hl : 9007 / 4 < Real.log n) (hr : Real.log n ≤ 9039 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row162_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 164 ?_)
  change ((9007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Use the certified witness for cell 165 and enlarge its bound using the strict left endpoint. -/
private theorem uniform_cell_165 (hl : 9039 / 4 < Real.log n) (hr : Real.log n ≤ 9055 / 4) :
    HasRejectingPrime n X := by
  have hw := gaussian_k197_row163_witness hn ho hu hGRH ⟨hl.le, hr⟩
  refine HasRejectingPrime.mono hw (hcell 165 ?_)
  change ((9039 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
  simpa only [Nat.cast_ofNat] using hl

/-- Combine cells 163 through 165 at their shared endpoints to cover the full interval. -/
private theorem uniform_cells_163_165 (hl : 8975 / 4 < Real.log n) (hr : Real.log n ≤ 9055 / 4) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (9007 / 4) (uniform_cell_163 hn ho hu hGRH hcell)
      (uniform_cells_join (9039 / 4) (uniform_cell_164 hn ho hu hGRH hcell)
        (uniform_cell_165 hn ho hu hGRH hcell))
      hl hr

end

/-- For a uniform Korselt triple in the compressed interval above the K137 cells, use the
certified witness at the scale of its cell. The cutoff comparison is needed only for cells
whose left endpoint is strictly below the input logarithm. The right endpoint of each cell
is handled by that cell before proceeding to the next. -/
theorem uniform_gaussian_cells {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hLow : 2657 / 4 < Real.log n) (hHigh : Real.log n ≤ 9055 / 4)
    (hcell :
      ∀ i : Fin 166,
        gaussianCompressedLeft i < Real.log n →
          (gaussianCompressedScale i * Real.log n / 2) ^ 2 ≤ X) :
    HasRejectingPrime n X := by
  exact
    uniform_cells_join (3631 / 4)
      (uniform_cells_join (2727 / 4) (uniform_cells_3_34 hn ho hu hGRH hcell)
        (uniform_cells_join (2927 / 4) (uniform_cells_35_66 hn ho hu hGRH hcell)
          (uniform_cells_67_98 hn ho hu hGRH hcell)))
      (uniform_cells_join (5903 / 4) (uniform_cells_99_130 hn ho hu hGRH hcell)
        (uniform_cells_join (8975 / 4) (uniform_cells_131_162 hn ho hu hGRH hcell)
          (uniform_cells_163_165 hn ho hu hGRH hcell)))
      hLow hHigh

end PseudoPrime.PrimeTestBounds.MillerRabin
