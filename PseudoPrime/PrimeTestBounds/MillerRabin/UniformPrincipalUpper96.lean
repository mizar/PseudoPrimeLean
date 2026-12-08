/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block9
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block10
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper96Block11

/-! # Full principal upper bound at cutoff 96 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the independently checked numerical blocks at cutoff 96. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper96Block0 ++ uniformUpper96Block1 ++ uniformUpper96Block2 ++ uniformUpper96Block3 ++
    uniformUpper96Block4 ++
    uniformUpper96Block5 ++
    uniformUpper96Block6 ++
    uniformUpper96Block7 ++
    uniformUpper96Block8 ++
    uniformUpper96Block9 ++
    uniformUpper96Block10 ++
    uniformUpper96Block11

/-- Every row passes the numerical upper weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper96_check0, uniform_upper96_check1,
    uniform_upper96_check2, uniform_upper96_check3, uniform_upper96_check4, uniform_upper96_check5,
    uniform_upper96_check6, uniform_upper96_check7, uniform_upper96_check8, uniform_upper96_check9,
    uniform_upper96_check10, uniform_upper96_check11, Bool.and_self]

/-- Each supported prime power selects a row at the correct cutoff. -/
private theorem row_covered :
    ∀ n ∈ Finset.Ioc 0 1344,
      IsPrimePow n →
        uniformUpperLookup 96 rows n ∈ rows ∧
          (uniformUpperLookup 96 rows n).index = n ∧ (uniformUpperLookup 96 rows n).cut = 96 := by
  decide +kernel

/-- The exact rational sum of the checked upper inputs has the stated cap. -/
private theorem sum_checked :
    (∑ n ∈ Finset.Ioc 0 1344,
          quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight 96 rows n :
        ℚ) ≤
      32560 / 10000 := by
  decide +kernel

/-- The full principal series at cutoff 96 is bounded by the rational certificate. -/
public theorem uniform_principal_upper96 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 96 n).re ≤
      32560 / 10000 := by
  have h :=
    uniform_principal_upper_of_rows (X := 96) (N := 1344) (by decide) (by decide) (by decide) rows
      rows_checked row_covered sum_checked
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
