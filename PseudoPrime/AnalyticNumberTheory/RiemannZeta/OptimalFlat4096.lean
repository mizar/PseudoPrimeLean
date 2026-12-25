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

/-! # Packed endpoint checks for centers 4033 through 4096 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4033 through 4048 from the shared integer table. -/
private theorem flat_4048 : shortBatch 4032 16 = true := by
  decide +kernel

/-- Verify centers 4049 through 4064 from the shared integer table. -/
private theorem flat_4064 : shortBatch 4048 16 = true := by
  decide +kernel

/-- Verify centers 4065 through 4080 from the shared integer table. -/
private theorem flat_4080 : shortBatch 4064 16 = true := by
  decide +kernel

/-- Verify centers 4081 through 4096 from the shared integer table. -/
private theorem flat_4096 : shortBatch 4080 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4096 : shortBatch 4032 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4048 flat_4064)
      (short_batch_join (k := 16) flat_4080 flat_4096)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
