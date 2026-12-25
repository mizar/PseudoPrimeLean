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

/-! # Packed endpoint checks for centers 1345 through 1408 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1345 through 1360 from the shared integer table. -/
private theorem flat_1360 : shortBatch 1344 16 = true := by
  decide +kernel

/-- Verify centers 1361 through 1376 from the shared integer table. -/
private theorem flat_1376 : shortBatch 1360 16 = true := by
  decide +kernel

/-- Verify centers 1377 through 1392 from the shared integer table. -/
private theorem flat_1392 : shortBatch 1376 16 = true := by
  decide +kernel

/-- Verify centers 1393 through 1408 from the shared integer table. -/
private theorem flat_1408 : shortBatch 1392 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1408 : shortBatch 1344 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1360 flat_1376)
      (short_batch_join (k := 16) flat_1392 flat_1408)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
