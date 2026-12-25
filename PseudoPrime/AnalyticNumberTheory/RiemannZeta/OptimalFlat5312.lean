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

/-! # Packed endpoint checks for centers 5249 through 5312 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5249 through 5264 from the shared integer table. -/
private theorem flat_5264 : shortBatch 5248 16 = true := by
  decide +kernel

/-- Verify centers 5265 through 5280 from the shared integer table. -/
private theorem flat_5280 : shortBatch 5264 16 = true := by
  decide +kernel

/-- Verify centers 5281 through 5296 from the shared integer table. -/
private theorem flat_5296 : shortBatch 5280 16 = true := by
  decide +kernel

/-- Verify centers 5297 through 5312 from the shared integer table. -/
private theorem flat_5312 : shortBatch 5296 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5312 : shortBatch 5248 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5264 flat_5280)
      (short_batch_join (k := 16) flat_5296 flat_5312)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
