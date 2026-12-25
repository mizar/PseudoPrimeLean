/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortJoin
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInput
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCenters

/-! # Packed endpoint checks for centers 3265 through 3328 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3265 through 3280 from the shared integer table. -/
private theorem flat_3280 : shortBatch 3264 16 = true := by
  decide +kernel

/-- Verify centers 3281 through 3296 from the shared integer table. -/
private theorem flat_3296 : shortBatch 3280 16 = true := by
  decide +kernel

/-- Verify centers 3297 through 3312 from the shared integer table. -/
private theorem flat_3312 : shortBatch 3296 16 = true := by
  decide +kernel

/-- Verify centers 3313 through 3328 from the shared integer table. -/
private theorem flat_3328 : shortBatch 3312 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3328 : shortBatch 3264 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3280 flat_3296)
      (short_batch_join (k := 16) flat_3312 flat_3328)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
