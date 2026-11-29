/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogLowCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeHalfLocal

/-! # Low coefficient bound for nonuniform squarefree triples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A squarefree nonuniform triple satisfies the coefficient four twenty-fifths
from logarithm eight through twenty by the marked-factor half-logarithm bound. -/
theorem three_nonuniform_8_to20 : BoundOn ThreeNonUKT (4 / 25) 8 20 := by
  exact bound_half_log_8_to20 three_nonuniform_half_log

end PseudoPrime.PrimeTestBounds.MillerRabin
