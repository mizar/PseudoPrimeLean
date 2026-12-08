/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper66Block8

/-! # Full principal upper bound at cutoff 66 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the independently checked numerical blocks at cutoff 66. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper66Block0 ++ uniformUpper66Block1 ++ uniformUpper66Block2 ++ uniformUpper66Block3 ++
    uniformUpper66Block4 ++
    uniformUpper66Block5 ++
    uniformUpper66Block6 ++
    uniformUpper66Block7 ++
    uniformUpper66Block8

/-- Every row passes the numerical upper weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper66_check0, uniform_upper66_check1,
    uniform_upper66_check2, uniform_upper66_check3, uniform_upper66_check4, uniform_upper66_check5,
    uniform_upper66_check6, uniform_upper66_check7, uniform_upper66_check8, Bool.and_self]

/-- Each supported prime power selects a row at the correct cutoff. -/
private theorem row_covered :
    ∀ n ∈ Finset.Ioc 0 924,
      IsPrimePow n →
        uniformUpperLookup 66 rows n ∈ rows ∧
          (uniformUpperLookup 66 rows n).index = n ∧ (uniformUpperLookup 66 rows n).cut = 66 := by
  decide +kernel

/-- The exact rational sum of the checked upper inputs has the stated cap. -/
private theorem sum_checked :
    (∑ n ∈ Finset.Ioc 0 924, quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight 66 rows n :
        ℚ) ≤
      26397 / 10000 := by
  decide +kernel

/-- The full principal series at cutoff 66 is bounded by the rational certificate. -/
public theorem uniform_principal_upper66 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 66 n).re ≤
      26397 / 10000 := by
  have h :=
    uniform_principal_upper_of_rows (X := 66) (N := 924) (by decide) (by decide) (by decide) rows
      rows_checked row_covered sum_checked
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
