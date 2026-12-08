/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFineWeightCertificate

/-! # Principal prefix lower bound at uniform Korselt cutoff 52 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Fixed-point lower weights at the prime powers through 52. -/
private def rows : List QuarterFineWeightRow :=
  [⟨52, 2, 5, 32580, 32581, 63538, 14143, 1740122, 106162⟩,
    ⟨52, 3, 4, 28526, 28527, 59160, 17321, 2695962, 93978⟩,
    ⟨52, 4, 4, 25649, 25650, 56052, 20000, 3678684, 84799⟩,
    ⟨52, 5, 3, 23418, 23419, 53643, 22361, 4680735, 77471⟩,
    ⟨52, 7, 3, 20053, 20054, 50009, 26458, 6731885, 66307⟩,
    ⟨52, 8, 3, 18718, 18719, 48567, 28285, 7776102, 61895⟩,
    ⟨52, 9, 3, 17540, 17541, 47295, 30000, 8830885, 58035⟩,
    ⟨52, 11, 2, 15533, 15534, 45127, 33167, 10968804, 51569⟩,
    ⟨52, 13, 2, 13862, 13863, 43323, 36056, 13137296, 46327⟩,
    ⟨52, 16, 2, 11786, 11787, 41080, 40000, 16440622, 40065⟩,
    ⟨52, 17, 2, 11180, 11181, 40426, 41232, 17551778, 38293⟩,
    ⟨52, 19, 1, 10068, 10069, 39225, 43589, 19791553, 35127⟩,
    ⟨52, 23, 1, 8157, 8158, 37161, 47959, 24328664, 29951⟩,
    ⟨52, 25, 1, 7323, 7324, 36260, 50000, 26622461, 27807⟩,
    ⟨52, 27, 1, 6554, 6555, 35430, 51962, 28926417, 25892⟩,
    ⟨52, 29, 1, 5839, 5840, 34658, 53852, 31247997, 24173⟩,
    ⟨52, 31, 1, 5172, 5173, 33937, 55678, 33584185, 22623⟩,
    ⟨52, 32, 1, 4855, 4856, 33595, 56569, 34752630, 21902⟩,
    ⟨52, 37, 0, 3403, 3404, 32027, 60828, 40652294, 18761⟩,
    ⟨52, 41, 0, 2376, 2377, 30918, 64032, 45420124, 16695⟩,
    ⟨52, 43, 0, 1900, 1901, 30404, 65575, 47815759, 15782⟩,
    ⟨52, 47, 0, 1010, 1011, 29442, 68557, 52644158, 14153⟩,
    ⟨52, 49, 0, 594, 595, 28993, 70000, 55061749, 13425⟩]

/-- Check the logarithm, exponential, and square-root enclosures. -/
private theorem rows_checked : rows.all QuarterFineWeightRow.check = true := by decide +kernel

/-- The selected prime-power indices in the checked lower sum. -/
private def indices : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49}

/-- Find the row for a supported index, with a zero default. -/
private def row (n : ℕ) : QuarterFineWeightRow :=
  (rows.find? (fun r ↦ r.b == n)).getD ⟨52, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational lower weight supplied by the selected row. -/
private def weight (n : ℕ) : ℚ :=
  ((row n).weight : ℚ) / 1000000

/-- Each selected index uses a certified row at the correct cutoff. -/
private theorem row_mem : ∀ n ∈ indices, row n ∈ rows ∧ (row n).b = n ∧ (row n).cut = 52 := by
  decide +kernel

/-- The corresponding checked lower weight applies to the actual principal weight. -/
private theorem weight_sound (n : ℕ) (hn : n ∈ indices) :
    (weight n : ℝ) ≤ refinedScaledWeight 52 n := by
  obtain ⟨hm, hb, hc⟩ := row_mem n hn
  have h := (row n).sound (List.all_eq_true.mp rows_checked _ hm)
  rw [hc, hb] at h
  simpa only [weight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat] using h

/-- Exact rational reduction certifies the sum of the lower weighted rows. -/
private theorem lower_sum :
    (1689 / 1000 : ℚ) ≤ ∑ n ∈ indices, refinedPsiLower n (refinedEulerData n) * weight n := by
  decide +kernel

/-- The finite principal sum at cutoff 52 is at least 1.689.
The reduced rational lower weights leave positive slack in the cell budget. -/
public theorem uniform_principal_lower52 :
    (1689 / 1000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 52,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 52 n).re := by
  have hs :=
    target028_principal_rows_lower (X := 52) (by norm_num only) indices weight (by decide +kernel)
      (by
        norm_num only [Nat.floor_ofNat]; decide +kernel)
      (fun n _ ↦ div_nonneg (Nat.cast_nonneg (row n).weight) (by norm_num only)) weight_sound
  have hr := (Rat.cast_le (K := ℝ)).mpr lower_sum
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  simpa only [Nat.floor_ofNat] using hr.trans hs

end PseudoPrime.PrimeTestBounds.MillerRabin
