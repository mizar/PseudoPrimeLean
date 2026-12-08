/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFineWeightCertificate

/-! # Principal prefix lower bound at uniform Korselt cutoff 46 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Fixed-point lower weights at the prime powers through 46. -/
private def rows : List QuarterFineWeightRow :=
  [⟨46, 2, 5, 31354, 31355, 62214, 14143, 1986462, 109078⟩,
    ⟨46, 3, 4, 27300, 27301, 57836, 17321, 3077616, 95802⟩,
    ⟨46, 4, 4, 24423, 24424, 54728, 20000, 4199457, 85898⟩,
    ⟨46, 5, 3, 22192, 22193, 52319, 22361, 5343363, 78049⟩,
    ⟨46, 7, 3, 18827, 18828, 48685, 26458, 7684883, 66190⟩,
    ⟨46, 8, 3, 17491, 17492, 47242, 28285, 8877813, 61536⟩,
    ⟨46, 9, 2, 16314, 16315, 45971, 30000, 10081028, 57482⟩,
    ⟨46, 11, 2, 14307, 14308, 43803, 33167, 12521601, 50724⟩,
    ⟨46, 13, 2, 12636, 12637, 41998, 36056, 14998576, 45287⟩,
    ⟨46, 16, 2, 10560, 10561, 39756, 40000, 18768037, 38826⟩,
    ⟨46, 17, 1, 9954, 9955, 39102, 41232, 20036493, 37009⟩,
    ⟨46, 19, 1, 8842, 8843, 37901, 43589, 22593342, 33773⟩,
    ⟨46, 23, 1, 6931, 6932, 35837, 47959, 27772748, 28518⟩,
    ⟨46, 25, 1, 6097, 6098, 34936, 50000, 30391266, 26356⟩,
    ⟨46, 27, 1, 5328, 5329, 34106, 51962, 33021381, 24432⟩,
    ⟨46, 29, 1, 4613, 4614, 33334, 53852, 35671615, 22711⟩,
    ⟨46, 31, 1, 3946, 3947, 32613, 55678, 38338525, 21165⟩,
    ⟨46, 32, 1, 3629, 3630, 32271, 56569, 39672381, 20449⟩,
    ⟨46, 37, 0, 2177, 2178, 30703, 60828, 46407230, 17341⟩,
    ⟨46, 41, 0, 1150, 1151, 29594, 64032, 51850017, 15312⟩,
    ⟨46, 43, 0, 674, 675, 29079, 65575, 54590249, 14421⟩]

/-- Check the logarithm, exponential, and square-root enclosures. -/
private theorem rows_checked : rows.all QuarterFineWeightRow.check = true := by decide +kernel

/-- The selected prime-power indices in the checked lower sum. -/
private def indices : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43}

/-- Find the row for a supported index, with a zero default. -/
private def row (n : ℕ) : QuarterFineWeightRow :=
  (rows.find? (fun r ↦ r.b == n)).getD ⟨46, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational lower weight supplied by the selected row. -/
private def weight (n : ℕ) : ℚ :=
  ((row n).weight : ℚ) / 1000000

/-- Each selected index uses a certified row at the correct cutoff. -/
private theorem row_mem : ∀ n ∈ indices, row n ∈ rows ∧ (row n).b = n ∧ (row n).cut = 46 := by
  decide +kernel

/-- The corresponding checked lower weight applies to the actual principal weight. -/
private theorem weight_sound (n : ℕ) (hn : n ∈ indices) :
    (weight n : ℝ) ≤ refinedScaledWeight 46 n := by
  obtain ⟨hm, hb, hc⟩ := row_mem n hn
  have h := (row n).sound (List.all_eq_true.mp rows_checked _ hm)
  rw [hc, hb] at h
  simpa only [weight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat] using h

/-- Exact rational reduction certifies the sum of the lower weighted rows. -/
private theorem lower_sum :
    (1565 / 1000 : ℚ) ≤ ∑ n ∈ indices, refinedPsiLower n (refinedEulerData n) * weight n := by
  decide +kernel

/-- The finite principal sum at cutoff 46 is at least 1.565.
The reduced rational lower weights leave positive slack in the cell budget. -/
public theorem uniform_principal_lower46 :
    (1565 / 1000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 46,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 46 n).re := by
  have hs :=
    target028_principal_rows_lower (X := 46) (by norm_num only) indices weight (by decide +kernel)
      (by
        norm_num only [Nat.floor_ofNat]; decide +kernel)
      (fun n _ ↦ div_nonneg (Nat.cast_nonneg (row n).weight) (by norm_num only)) weight_sound
  have hr := (Rat.cast_le (K := ℝ)).mpr lower_sum
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  simpa only [Nat.floor_ofNat] using hr.trans hs

end PseudoPrime.PrimeTestBounds.MillerRabin
