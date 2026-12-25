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

/-! # Packed endpoint checks for centers 3393 through 3456 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3393 through 3408 from the shared integer table. -/
private theorem flat_3408 : shortBatch 3392 16 = true := by
  decide +kernel

/-- Verify centers 3409 through 3424 from the shared integer table. -/
private theorem flat_3424 : shortBatch 3408 16 = true := by
  decide +kernel

/-- Verify centers 3425 through 3440 from the shared integer table. -/
private theorem flat_3440 : shortBatch 3424 16 = true := by
  decide +kernel

/-- Verify centers 3441 through 3456 from the shared integer table. -/
private theorem flat_3456 : shortBatch 3440 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3456 : shortBatch 3392 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3408 flat_3424)
      (short_batch_join (k := 16) flat_3440 flat_3456)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
