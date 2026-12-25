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

/-! # Packed endpoint checks for centers 5121 through 5184 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5121 through 5136 from the shared integer table. -/
private theorem flat_5136 : shortBatch 5120 16 = true := by
  decide +kernel

/-- Verify centers 5137 through 5152 from the shared integer table. -/
private theorem flat_5152 : shortBatch 5136 16 = true := by
  decide +kernel

/-- Verify centers 5153 through 5168 from the shared integer table. -/
private theorem flat_5168 : shortBatch 5152 16 = true := by
  decide +kernel

/-- Verify centers 5169 through 5184 from the shared integer table. -/
private theorem flat_5184 : shortBatch 5168 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5184 : shortBatch 5120 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5136 flat_5152)
      (short_batch_join (k := 16) flat_5168 flat_5184)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
