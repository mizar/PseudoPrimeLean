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

/-! # Packed endpoint checks for centers 5313 through 5376 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5313 through 5328 from the shared integer table. -/
private theorem flat_5328 : shortBatch 5312 16 = true := by
  decide +kernel

/-- Verify centers 5329 through 5344 from the shared integer table. -/
private theorem flat_5344 : shortBatch 5328 16 = true := by
  decide +kernel

/-- Verify centers 5345 through 5360 from the shared integer table. -/
private theorem flat_5360 : shortBatch 5344 16 = true := by
  decide +kernel

/-- Verify centers 5361 through 5376 from the shared integer table. -/
private theorem flat_5376 : shortBatch 5360 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5376 : shortBatch 5312 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5328 flat_5344)
      (short_batch_join (k := 16) flat_5360 flat_5376)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
