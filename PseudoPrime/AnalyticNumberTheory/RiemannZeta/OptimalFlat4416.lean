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

/-! # Packed endpoint checks for centers 4353 through 4416 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4353 through 4368 from the shared integer table. -/
private theorem flat_4368 : shortBatch 4352 16 = true := by
  decide +kernel

/-- Verify centers 4369 through 4384 from the shared integer table. -/
private theorem flat_4384 : shortBatch 4368 16 = true := by
  decide +kernel

/-- Verify centers 4385 through 4400 from the shared integer table. -/
private theorem flat_4400 : shortBatch 4384 16 = true := by
  decide +kernel

/-- Verify centers 4401 through 4416 from the shared integer table. -/
private theorem flat_4416 : shortBatch 4400 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4416 : shortBatch 4352 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4368 flat_4384)
      (short_batch_join (k := 16) flat_4400 flat_4416)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
