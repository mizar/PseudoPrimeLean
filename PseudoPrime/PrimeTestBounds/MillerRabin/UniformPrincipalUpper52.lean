/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper52Block7

/-! # Full principal sum at uniform Korselt cutoff 52 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the independently checked rows for the supported prime powers. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper52Block0 ++ uniformUpper52Block1 ++ uniformUpper52Block2 ++ uniformUpper52Block3 ++
    uniformUpper52Block4 ++
    uniformUpper52Block5 ++
    uniformUpper52Block6 ++
    uniformUpper52Block7

/-- Each row satisfies the numerical upper-weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper52_check0, uniform_upper52_check1,
    uniform_upper52_check2, uniform_upper52_check3, uniform_upper52_check4, uniform_upper52_check5,
    uniform_upper52_check6, uniform_upper52_check7, Bool.and_self]

/-- Select the row at the indicated index, with zero weight outside the table. -/
private def row (n : ℕ) : UniformFineUpperRow :=
  (rows.find? (fun r ↦ r.index == n)).getD ⟨52, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational upper weight supplied by the row. -/
private def weight (n : ℕ) : ℚ :=
  ((row n).weight : ℚ) / 100000000

/-- Every supported prime power uses a checked row at the right cutoff. -/
private theorem row_mem :
    ∀ n ∈ Finset.Ioc 0 728, IsPrimePow n → row n ∈ rows ∧ (row n).index = n ∧ (row n).cut = 52 := by
  decide +kernel

/-- The checked row bounds the principal weight at a supported prime power. -/
private theorem weight_sound {n : ℕ} (hn : n ∈ Finset.Ioc 0 728) (hp : IsPrimePow n) :
    refinedScaledWeight 52 n ≤ (weight n : ℝ) := by
  obtain ⟨hm, hi, hx⟩ := row_mem n hn hp
  have h := (row n).sound (List.all_eq_true.mp rows_checked _ hm)
  rw [hx, hi] at h
  simpa only [weight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat] using h

/-- Every supported prime power has an existing Euler atom. -/
private theorem euler_mem : ∀ n ∈ Finset.Ioc 0 728, IsPrimePow n → n ∈ refinedEulerPrefixSet := by
  decide +kernel

/-- Exact rational summation of the upper weights and Euler atoms. -/
private theorem upper_sum :
    (∑ n ∈ Finset.Ioc 0 728, quarterPsiUpper n (refinedEulerData n) * weight n : ℚ) ≤
      11501 / 5000 := by
  decide +kernel

/-- The complete principal series at cutoff 52 is at most 2.3002.
Checked support, weight and Euler bounds reduce the full series to a rational sum. -/
public theorem uniform_principal_upper52 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 52 n).re ≤
      11501 / 5000 := by
  have h :=
    quarter_principal_rows_upper (X := 52) (by norm_num only) 728
      (by norm_num only [Nat.floor_ofNat]) refinedEulerData weight
      (fun n hn hpow ↦ refined_euler_prefix_check n (euler_mem n hn hpow) hpow)
      (fun n _ ↦ div_nonneg (Nat.cast_nonneg (row n).weight) (by norm_num only))
      (fun _ hn hp ↦ weight_sound hn hp)
  have hr := (Rat.cast_le (K := ℝ)).mpr upper_sum
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
  exact h.trans hr

end PseudoPrime.PrimeTestBounds.MillerRabin
