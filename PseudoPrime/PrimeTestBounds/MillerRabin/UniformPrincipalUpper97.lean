/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper97Block11

/-! # Full principal upper bound at cutoff 97 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the independently checked numerical blocks at cutoff 97. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper97Block0 ++ uniformUpper97Block1 ++ uniformUpper97Block2 ++ uniformUpper97Block3 ++
    uniformUpper97Block4 ++
    uniformUpper97Block5 ++
    uniformUpper97Block6 ++
    uniformUpper97Block7 ++
    uniformUpper97Block8 ++
    uniformUpper97Block9 ++
    uniformUpper97Block10 ++
    uniformUpper97Block11

/-- Every row passes the numerical upper weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper97_check0, uniform_upper97_check1,
    uniform_upper97_check2, uniform_upper97_check3, uniform_upper97_check4, uniform_upper97_check5,
    uniform_upper97_check6, uniform_upper97_check7, uniform_upper97_check8, uniform_upper97_check9,
    uniform_upper97_check10, uniform_upper97_check11, Bool.and_self]

/-- Each supported prime power selects a row at the correct cutoff. -/
private theorem row_covered :
    ∀ n ∈ Finset.Ioc 0 1358,
      IsPrimePow n →
        uniformUpperLookup 97 rows n ∈ rows ∧
          (uniformUpperLookup 97 rows n).index = n ∧ (uniformUpperLookup 97 rows n).cut = 97 := by
  decide +kernel

/-- The exact rational sum of the checked upper inputs has the stated cap. -/
private theorem sum_checked :
    (∑ n ∈ Finset.Ioc 0 1358,
          quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight 97 rows n :
        ℚ) ≤
      163731 / 50000 := by
  decide +kernel

/-- The full principal series at cutoff 97 is bounded by the rational certificate. -/
public theorem uniform_principal_upper97 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 97 n).re ≤
      163731 / 50000 := by
  have h :=
    uniform_principal_upper_of_rows (X := 97) (N := 1358) (by decide) (by decide) (by decide) rows
      rows_checked row_covered sum_checked
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
