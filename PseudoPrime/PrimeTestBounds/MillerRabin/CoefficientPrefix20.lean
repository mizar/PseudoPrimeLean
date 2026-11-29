/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.FourLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix205
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefixTwenty
import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell40
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell46
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell52
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell56
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell59

/-! # All five factor classes through logarithm 20 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite classification and the first five finite cells certify
coefficient 0.16 for uniform Korselt triples on [8, 20] under GRH. -/
public theorem uniform_bound_eight_to_twenty : BoundOn UniformKorseltTriple (4 / 25) 8 20 := by
  have h52 :=
    (uniform_bound_8_to_16395.join uniform_bound_16395_to_1715 le_rfl).join
      uniform_bound_1715_to_1821 le_rfl
  exact (h52.join uniform_bound_1821_to_1921 le_rfl).join uniform_bound_1921_to_twenty le_rfl

/-- Under GRH, odd composites with logarithm between 8 and 20 have a
rejecting prime bounded by 0.16 times the squared logarithm.
Restrict the four nonuniform factor bounds to the uniform prefix. -/
public theorem bound_eight_to_twenty : BoundOn (fun _ ↦ True) (4 / 25) 8 20 := by
  exact
    BoundOn.all_types (semi_bound_eight_to_205.restrict le_rfl (by norm_num only))
      square_bound_eight_to_twenty four_bound_eight_to_twenty three_nonuniform_8_to20
      uniform_bound_eight_to_twenty

end PseudoPrime.PrimeTestBounds.MillerRabin
