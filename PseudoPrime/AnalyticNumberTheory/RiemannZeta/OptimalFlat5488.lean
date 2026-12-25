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

/-! # Packed endpoint checks for centers 5441 through 5488 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5441 through 5452 from the shared integer table. -/
private theorem flat_5452 : shortBatch 5440 12 = true := by
  decide +kernel

/-- Verify centers 5453 through 5464 from the shared integer table. -/
private theorem flat_5464 : shortBatch 5452 12 = true := by
  decide +kernel

/-- Verify centers 5465 through 5476 from the shared integer table. -/
private theorem flat_5476 : shortBatch 5464 12 = true := by
  decide +kernel

/-- Verify centers 5477 through 5488 from the shared integer table. -/
private theorem flat_5488 : shortBatch 5476 12 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5488 : shortBatch 5440 48 = true := by
  exact
    short_batch_join (j := 24) (k := 24) (short_batch_join (k := 12) flat_5452 flat_5464)
      (short_batch_join (k := 12) flat_5476 flat_5488)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
