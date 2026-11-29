/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu1Witness68
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu6Witness
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix466

/-! # Semiprime and square-factor prefixes through log 513 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- From log 46.6, a restricted NU1 witness and the higher RH interval
cover the nonuniform classes at the adopted coefficient. -/
private theorem nonuniform_466_to_513 {P : ℕ → Prop} (hp : ∀ n, P n → ¬UniformKorseltTriple n) :
    BoundOn P (249 / 1000) (233 / 5) 513 := by
  intro n hn ho hc hp' hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  by_cases h : Real.log n ≤ 68
  · exact
      (nu1_witness_to_68 hn ho hc (hp n hp') hg hL h).mono
        (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  · exact nu6_witness hn ho hc (hp n hp') hg (le_of_not_ge h) hU

/-- The adopted semiprime coefficient holds from log 8 through 513 under GRH. -/
public theorem semi_bound_eight_to_513 : BoundOn SemiFactors (249 / 1000) 8 513 := by
  exact
    (semi_bound_eight_to_466.weaken (by norm_num only)).join
      (nonuniform_466_to_513 (fun _ ↦ SemiFactors.not_uniform)) (by norm_num only)

/-- The adopted square-factor coefficient holds from log 8 through 513 under GRH. -/
public theorem square_bound_eight_to_513 : BoundOn SquareFactor (249 / 1000) 8 513 := by
  have h := nonuniform_466_to_513 (fun _ ↦ SquareFactor.not_uniform)
  exact
    (square_bound_eight_to_55.weaken (by norm_num only)).join
      (h.restrict (show (233 / 5 : ℚ) ≤ 55 by norm_num only) le_rfl) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
