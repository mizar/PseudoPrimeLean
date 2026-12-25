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

/-! # Packed endpoint checks for centers 1281 through 1344 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1281 through 1296 from the shared integer table. -/
private theorem flat_1296 : shortBatch 1280 16 = true := by
  decide +kernel

/-- Verify centers 1297 through 1312 from the shared integer table. -/
private theorem flat_1312 : shortBatch 1296 16 = true := by
  decide +kernel

/-- Verify centers 1313 through 1328 from the shared integer table. -/
private theorem flat_1328 : shortBatch 1312 16 = true := by
  decide +kernel

/-- Verify centers 1329 through 1344 from the shared integer table. -/
private theorem flat_1344 : shortBatch 1328 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1344 : shortBatch 1280 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1296 flat_1312)
      (short_batch_join (k := 16) flat_1328 flat_1344)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
