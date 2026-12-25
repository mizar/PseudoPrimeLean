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

/-! # Packed endpoint checks for centers 3329 through 3392 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3329 through 3344 from the shared integer table. -/
private theorem flat_3344 : shortBatch 3328 16 = true := by
  decide +kernel

/-- Verify centers 3345 through 3360 from the shared integer table. -/
private theorem flat_3360 : shortBatch 3344 16 = true := by
  decide +kernel

/-- Verify centers 3361 through 3376 from the shared integer table. -/
private theorem flat_3376 : shortBatch 3360 16 = true := by
  decide +kernel

/-- Verify centers 3377 through 3392 from the shared integer table. -/
private theorem flat_3392 : shortBatch 3376 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3392 : shortBatch 3328 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3344 flat_3360)
      (short_batch_join (k := 16) flat_3376 flat_3392)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
