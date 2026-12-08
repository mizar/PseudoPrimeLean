/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper82Block10

/-! # Full principal upper bound at cutoff 82 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the independently checked numerical blocks at cutoff 82. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper82Block0 ++ uniformUpper82Block1 ++ uniformUpper82Block2 ++ uniformUpper82Block3 ++
    uniformUpper82Block4 ++
    uniformUpper82Block5 ++
    uniformUpper82Block6 ++
    uniformUpper82Block7 ++
    uniformUpper82Block8 ++
    uniformUpper82Block9 ++
    uniformUpper82Block10

/-- Every row passes the numerical upper weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper82_check0, uniform_upper82_check1,
    uniform_upper82_check2, uniform_upper82_check3, uniform_upper82_check4, uniform_upper82_check5,
    uniform_upper82_check6, uniform_upper82_check7, uniform_upper82_check8, uniform_upper82_check9,
    uniform_upper82_check10, Bool.and_self]

/-- Each supported prime power selects a row at the correct cutoff. -/
private theorem row_covered :
    ∀ n ∈ Finset.Ioc 0 1148,
      IsPrimePow n →
        uniformUpperLookup 82 rows n ∈ rows ∧
          (uniformUpperLookup 82 rows n).index = n ∧ (uniformUpperLookup 82 rows n).cut = 82 := by
  decide +kernel

/-- The exact rational sum of the checked upper inputs has the stated cap. -/
private theorem sum_checked :
    (∑ n ∈ Finset.Ioc 0 1148,
          quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight 82 rows n :
        ℚ) ≤
      29835 / 10000 := by
  decide +kernel

/-- The full principal series at cutoff 82 is bounded by the rational certificate. -/
public theorem uniform_principal_upper82 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 82 n).re ≤
      29835 / 10000 := by
  have h :=
    uniform_principal_upper_of_rows (X := 82) (N := 1148) (by decide) (by decide) (by decide) rows
      rows_checked row_covered sum_checked
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
