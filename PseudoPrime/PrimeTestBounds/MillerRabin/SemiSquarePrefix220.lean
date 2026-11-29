/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiSquarePrefix120
import PseudoPrime.PrimeTestBounds.MillerRabin.Nu3Witness

/-! # Coefficient 0.235 for semiprimes and square factors -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The NU3 witness supplies the continuation on [120, 220] for a
factor class that excludes uniform triples. -/
private theorem nonuniform_120_to_220 {P : ℕ → Prop} (hp : ∀ n, P n → ¬UniformKorseltTriple n) :
    BoundOn P (47 / 200) 120 220 := by
  intro n hn ho hc hp' hg hL hU
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hL hU ⊢
  exact nu3_witness hn ho hc (hp n hp') hg hL hU

/-- Under GRH, distinct-prime semiprimes satisfy coefficient 0.235 throughout [8, 220]. -/
public theorem semi_bound_eight_to_220 : BoundOn SemiFactors (47 / 200) 8 220 := by
  exact
    (semi_bound_eight_to_120.weaken (by norm_num only)).join
      (nonuniform_120_to_220 (fun _ ↦ SemiFactors.not_uniform)) le_rfl

/-- Under GRH, odd composites with a square factor satisfy coefficient 0.235 on [8, 220]. -/
public theorem square_bound_eight_to_220 : BoundOn SquareFactor (47 / 200) 8 220 := by
  exact
    (square_bound_eight_to_120.weaken (by norm_num only)).join
      (nonuniform_120_to_220 (fun _ ↦ SquareFactor.not_uniform)) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
