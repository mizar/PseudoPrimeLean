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

/-! # Packed endpoint checks for centers 4289 through 4352 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4289 through 4304 from the shared integer table. -/
private theorem flat_4304 : shortBatch 4288 16 = true := by
  decide +kernel

/-- Verify centers 4305 through 4320 from the shared integer table. -/
private theorem flat_4320 : shortBatch 4304 16 = true := by
  decide +kernel

/-- Verify centers 4321 through 4336 from the shared integer table. -/
private theorem flat_4336 : shortBatch 4320 16 = true := by
  decide +kernel

/-- Verify centers 4337 through 4352 from the shared integer table. -/
private theorem flat_4352 : shortBatch 4336 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4352 : shortBatch 4288 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4304 flat_4320)
      (short_batch_join (k := 16) flat_4336 flat_4352)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
