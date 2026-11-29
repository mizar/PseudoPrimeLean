/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1Witness
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu2Witness
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466

/-! # Semiprime and square-factor prefixes at coefficient 0.23 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Any factor class excluding uniform triples inherits the NU1 and NU2 bounds. -/
private theorem nonuniform_466_to_120 {P : ℕ → Prop} (hP : ∀ n, P n → ¬UniformKorseltTriple n) :
    BoundOn P (23 / 100) (233 / 5) 120 := by
  intro n hn ho hc hp hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  by_cases h90 : Real.log n ≤ 90
  · exact nu1_witness hn ho hc (hP n hp) hg hL h90
  · exact nu2_witness hn ho hc (hP n hp) hg (le_of_not_ge h90) hU

/-- The semiprime prefix joins the shifted finite cells to the two nonuniform
intervals. Under GRH it gives coefficient 0.23 through log 120. -/
public theorem semi_bound_eight_to_120 : BoundOn SemiFactors (23 / 100) 8 120 := by
  exact
    (semi_bound_eight_to_466.weaken (by norm_num only)).join
      (nonuniform_466_to_120 (fun _ ↦ SemiFactors.not_uniform)) (by norm_num only)

/-- The square-factor prefix keeps the fixed witness through log 55 before
joining the nonuniform intervals at coefficient 0.23. -/
public theorem square_bound_eight_to_120 : BoundOn SquareFactor (23 / 100) 8 120 := by
  have h := nonuniform_466_to_120 (fun _ ↦ SquareFactor.not_uniform)
  exact
    (square_bound_eight_to_55.weaken (by norm_num only)).join
      (h.restrict (show (233 / 5 : ℚ) ≤ 55 by norm_num only) le_rfl) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
