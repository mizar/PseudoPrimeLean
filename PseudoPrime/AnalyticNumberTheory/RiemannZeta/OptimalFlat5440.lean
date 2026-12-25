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

/-! # Packed endpoint checks for centers 5377 through 5440 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5377 through 5392 from the shared integer table. -/
private theorem flat_5392 : shortBatch 5376 16 = true := by
  decide +kernel

/-- Verify centers 5393 through 5408 from the shared integer table. -/
private theorem flat_5408 : shortBatch 5392 16 = true := by
  decide +kernel

/-- Verify centers 5409 through 5424 from the shared integer table. -/
private theorem flat_5424 : shortBatch 5408 16 = true := by
  decide +kernel

/-- Verify centers 5425 through 5440 from the shared integer table. -/
private theorem flat_5440 : shortBatch 5424 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5440 : shortBatch 5376 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5392 flat_5408)
      (short_batch_join (k := 16) flat_5424 flat_5440)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
