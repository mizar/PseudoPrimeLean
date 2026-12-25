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

/-! # Packed endpoint checks for centers 4225 through 4288 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4225 through 4240 from the shared integer table. -/
private theorem flat_4240 : shortBatch 4224 16 = true := by
  decide +kernel

/-- Verify centers 4241 through 4256 from the shared integer table. -/
private theorem flat_4256 : shortBatch 4240 16 = true := by
  decide +kernel

/-- Verify centers 4257 through 4272 from the shared integer table. -/
private theorem flat_4272 : shortBatch 4256 16 = true := by
  decide +kernel

/-- Verify centers 4273 through 4288 from the shared integer table. -/
private theorem flat_4288 : shortBatch 4272 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4288 : shortBatch 4224 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4240 flat_4256)
      (short_batch_join (k := 16) flat_4272 flat_4288)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
