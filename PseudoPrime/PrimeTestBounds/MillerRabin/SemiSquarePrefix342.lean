/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu7Witness

/-! # Independent coefficient 0.24 for semiprimes and square factors -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The NU7 witness certifies any nonuniform factor class on [35, 342]. -/
private theorem nonuniform_35_to_342 {P : ℕ → Prop} (hp : ∀ n, P n → ¬UniformKorseltTriple n) :
    BoundOn P (6 / 25) 35 342 := by
  intro n hn ho hc hp' hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  exact nu7_witness hn ho hc (hp n hp') hg hL hU

/-- Under GRH, the finite semiprime prefix and NU7 give coefficient 0.24 on [8, 342]. -/
public theorem semi_bound_eight_to_342 : BoundOn SemiFactors (6 / 25) 8 342 := by
  exact
    (semi_bound_eight_to_466.weaken (by norm_num only)).join
      (nonuniform_35_to_342 (fun _ ↦ SemiFactors.not_uniform)) (by norm_num only)

/-- The square-factor coefficient 0.24 on [8, 342] uses the fixed cutoff 89
through log 35, followed by NU7. -/
public theorem square_bound_eight_to_342 : BoundOn SquareFactor (6 / 25) 8 342 := by
  exact
    (square_bound_eight_to_35.weaken (by norm_num only)).join
      (nonuniform_35_to_342 (fun _ ↦ SquareFactor.not_uniform)) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
