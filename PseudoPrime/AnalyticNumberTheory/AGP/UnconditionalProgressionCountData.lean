/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalNarrowThetaSupply
public import PseudoPrime.AnalyticNumberTheory.AGP.PrimorialProgressionCountData
import PseudoPrime.AnalyticNumberTheory.AGP.NarrowThetaFromFourPsi

/-! # Unconditional AGP progression count data -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- Construct the original AGP progression count data without analytic input assumptions.
Apply the unconditional narrow theta supply to the existing primorial seed and coarse sieve
bridge. This is the final analytic input to the finite-base Carmichael construction. -/
theorem agp_progression_count_data_exists_unconditional : AGPProgressionCountDataExists :=
  countData_at_four_cutoff

end PseudoPrime.AnalyticNumberTheory.AGP
