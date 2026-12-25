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

/-! # Packed endpoint checks for centers 1217 through 1280 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1217 through 1232 from the shared integer table. -/
private theorem flat_1232 : shortBatch 1216 16 = true := by
  decide +kernel

/-- Verify centers 1233 through 1248 from the shared integer table. -/
private theorem flat_1248 : shortBatch 1232 16 = true := by
  decide +kernel

/-- Verify centers 1249 through 1264 from the shared integer table. -/
private theorem flat_1264 : shortBatch 1248 16 = true := by
  decide +kernel

/-- Verify centers 1265 through 1280 from the shared integer table. -/
private theorem flat_1280 : shortBatch 1264 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1280 : shortBatch 1216 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1232 flat_1248)
      (short_batch_join (k := 16) flat_1264 flat_1280)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
