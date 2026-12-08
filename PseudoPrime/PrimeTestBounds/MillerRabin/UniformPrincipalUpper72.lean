/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block1
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block2
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block3
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block4
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block5
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block6
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block7
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block8
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformUpper72Block9

/-! # Full principal upper bound at cutoff 72 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the independently checked numerical blocks at cutoff 72. -/
private def rows : List UniformFineUpperRow :=
  uniformUpper72Block0 ++ uniformUpper72Block1 ++ uniformUpper72Block2 ++ uniformUpper72Block3 ++
    uniformUpper72Block4 ++
    uniformUpper72Block5 ++
    uniformUpper72Block6 ++
    uniformUpper72Block7 ++
    uniformUpper72Block8 ++
    uniformUpper72Block9

/-- Every row passes the numerical upper weight checker. -/
private theorem rows_checked : rows.all UniformFineUpperRow.check = true := by
  simp only [rows, List.all_append, uniform_upper72_check0, uniform_upper72_check1,
    uniform_upper72_check2, uniform_upper72_check3, uniform_upper72_check4, uniform_upper72_check5,
    uniform_upper72_check6, uniform_upper72_check7, uniform_upper72_check8, uniform_upper72_check9,
    Bool.and_self]

/-- Each supported prime power selects a row at the correct cutoff. -/
private theorem row_covered :
    ∀ n ∈ Finset.Ioc 0 1008,
      IsPrimePow n →
        uniformUpperLookup 72 rows n ∈ rows ∧
          (uniformUpperLookup 72 rows n).index = n ∧ (uniformUpperLookup 72 rows n).cut = 72 := by
  decide +kernel

/-- The exact rational sum of the checked upper inputs has the stated cap. -/
private theorem sum_checked :
    (∑ n ∈ Finset.Ioc 0 1008,
          quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight 72 rows n :
        ℚ) ≤
      69333 / 25000 := by
  decide +kernel

/-- The full principal series at cutoff 72 is bounded by the rational certificate. -/
public theorem uniform_principal_upper72 :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 72 n).re ≤
      69333 / 25000 := by
  have h :=
    uniform_principal_upper_of_rows (X := 72) (N := 1008) (by decide) (by decide) (by decide) rows
      rows_checked row_covered sum_checked
  simpa only [Rat.cast_ofNat, Rat.cast_div, Nat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
