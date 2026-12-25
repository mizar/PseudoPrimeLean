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

/-! # Packed endpoint checks for centers 1 through 128 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1 through 32 from the shared integer table. -/
private theorem flat_32 : shortBatch 0 32 = true := by
  decide +kernel

/-- Verify centers 33 through 64 from the shared integer table. -/
private theorem flat_64 : shortBatch 32 32 = true := by
  decide +kernel

/-- Verify centers 65 through 96 from the shared integer table. -/
private theorem flat_96 : shortBatch 64 32 = true := by
  decide +kernel

/-- Verify centers 97 through 128 from the shared integer table. -/
private theorem flat_128 : shortBatch 96 32 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_128 : shortBatch 0 128 = true := by
  exact
    short_batch_join (j := 64) (k := 64) (short_batch_join (k := 32) flat_32 flat_64)
      (short_batch_join (k := 32) flat_96 flat_128)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
