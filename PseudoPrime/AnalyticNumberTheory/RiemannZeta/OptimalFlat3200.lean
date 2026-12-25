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

/-! # Packed endpoint checks for centers 3137 through 3200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3137 through 3152 from the shared integer table. -/
private theorem flat_3152 : shortBatch 3136 16 = true := by
  decide +kernel

/-- Verify centers 3153 through 3168 from the shared integer table. -/
private theorem flat_3168 : shortBatch 3152 16 = true := by
  decide +kernel

/-- Verify centers 3169 through 3184 from the shared integer table. -/
private theorem flat_3184 : shortBatch 3168 16 = true := by
  decide +kernel

/-- Verify centers 3185 through 3200 from the shared integer table. -/
private theorem flat_3200 : shortBatch 3184 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3200 : shortBatch 3136 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3152 flat_3168)
      (short_batch_join (k := 16) flat_3184 flat_3200)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
