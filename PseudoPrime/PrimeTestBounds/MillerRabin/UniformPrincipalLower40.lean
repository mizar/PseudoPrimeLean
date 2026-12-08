/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteRows
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFineWeightCertificate

/-! # Principal prefix lower bound at uniform Korselt cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Fixed-point lower weights at the prime powers through forty. -/
private def rows : List QuarterFineWeightRow :=
  [⟨40, 2, 4, 29957, 29958, 60705, 14143, 2309957, 112189⟩,
    ⟨40, 3, 4, 25902, 25903, 56326, 17321, 3579197, 97612⟩,
    ⟨40, 4, 3, 23025, 23026, 53219, 20000, 4883406, 86848⟩,
    ⟨40, 5, 3, 20794, 20795, 50809, 22361, 6214253, 78407⟩,
    ⟨40, 7, 3, 17429, 17430, 47175, 26458, 8937434, 65759⟩,
    ⟨40, 8, 2, 16094, 16095, 45733, 28285, 10323774, 60838⟩,
    ⟨40, 9, 2, 14916, 14917, 44461, 30000, 11724142, 56570⟩,
    ⟨40, 11, 2, 12909, 12910, 42293, 33167, 14562520, 49502⟩,
    ⟨40, 13, 2, 11239, 11240, 40490, 36056, 17439745, 43855⟩,
    ⟨40, 16, 1, 9162, 9163, 38247, 40000, 21824922, 37203⟩,
    ⟨40, 17, 1, 8556, 8557, 37592, 41232, 23302314, 35348⟩,
    ⟨40, 19, 1, 7444, 7445, 36391, 43589, 26275921, 32053⟩,
    ⟨40, 23, 1, 5533, 5534, 34327, 47959, 32299553, 26744⟩,
    ⟨40, 25, 1, 4700, 4701, 33428, 50000, 35337813, 24575⟩,
    ⟨40, 27, 1, 3930, 3931, 32596, 51962, 38403696, 22657⟩,
    ⟨40, 29, 0, 3215, 3216, 31824, 53852, 41485909, 20949⟩,
    ⟨40, 31, 0, 2548, 2549, 31103, 55678, 44587517, 19421⟩,
    ⟨40, 32, 0, 2231, 2232, 30761, 56569, 46138787, 18715⟩,
    ⟨40, 37, 0, 779, 780, 29193, 60828, 53971394, 15672⟩]

/-- Check the logarithm, exponential, and square-root enclosures. -/
private theorem rows_checked : rows.all QuarterFineWeightRow.check = true := by decide +kernel

/-- The selected prime-power indices in the checked lower sum. -/
private def indices : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37}

/-- Find the row for a supported index, with a zero default. -/
private def row (n : ℕ) : QuarterFineWeightRow :=
  (rows.find? (fun r ↦ r.b == n)).getD ⟨40, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational lower weight supplied by the selected row. -/
private def weight (n : ℕ) : ℚ :=
  ((row n).weight : ℚ) / 1000000

/-- Each selected index uses a certified row at the correct cutoff. -/
private theorem row_mem : ∀ n ∈ indices, row n ∈ rows ∧ (row n).b = n ∧ (row n).cut = 40 := by
  decide +kernel

/-- The corresponding checked lower weight applies to the actual principal weight. -/
private theorem weight_sound (n : ℕ) (hn : n ∈ indices) :
    (weight n : ℝ) ≤ refinedScaledWeight 40 n := by
  obtain ⟨hm, hb, hc⟩ := row_mem n hn
  have h := (row n).sound (List.all_eq_true.mp rows_checked _ hm)
  rw [hc, hb] at h
  simpa only [weight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat] using h

/-- Exact rational reduction certifies the sum of the lower weighted rows. -/
private theorem lower_sum :
    (5641 / 4000 : ℚ) ≤ ∑ n ∈ indices, refinedPsiLower n (refinedEulerData n) * weight n := by
  decide +kernel

/-- The finite principal sum at cutoff forty is at least 1.41025.
The reduced rational lower weights leave positive slack in the cell budget. -/
public theorem uniform_principal_lower40 :
    (5641 / 4000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 40,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 40 n).re := by
  have hs :=
    target028_principal_rows_lower (X := 40) (by norm_num only) indices weight (by decide +kernel)
      (by
        norm_num only [Nat.floor_ofNat]; decide +kernel)
      (fun n _ ↦ div_nonneg (Nat.cast_nonneg (row n).weight) (by norm_num only)) weight_sound
  have hr := (Rat.cast_le (K := ℝ)).mpr lower_sum
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  simpa only [Nat.floor_ofNat] using hr.trans hs

end PseudoPrime.PrimeTestBounds.MillerRabin
