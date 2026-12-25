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

/-! # Packed endpoint checks for centers 1409 through 1472 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1409 through 1424 from the shared integer table. -/
private theorem flat_1424 : shortBatch 1408 16 = true := by
  decide +kernel

/-- Verify centers 1425 through 1440 from the shared integer table. -/
private theorem flat_1440 : shortBatch 1424 16 = true := by
  decide +kernel

/-- Verify centers 1441 through 1456 from the shared integer table. -/
private theorem flat_1456 : shortBatch 1440 16 = true := by
  decide +kernel

/-- Verify centers 1457 through 1472 from the shared integer table. -/
private theorem flat_1472 : shortBatch 1456 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1472 : shortBatch 1408 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1424 flat_1440)
      (short_batch_join (k := 16) flat_1456 flat_1472)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
