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

/-! # Packed endpoint checks for centers 1089 through 1152 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1089 through 1104 from the shared integer table. -/
private theorem flat_1104 : shortBatch 1088 16 = true := by
  decide +kernel

/-- Verify centers 1105 through 1120 from the shared integer table. -/
private theorem flat_1120 : shortBatch 1104 16 = true := by
  decide +kernel

/-- Verify centers 1121 through 1136 from the shared integer table. -/
private theorem flat_1136 : shortBatch 1120 16 = true := by
  decide +kernel

/-- Verify centers 1137 through 1152 from the shared integer table. -/
private theorem flat_1152 : shortBatch 1136 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1152 : shortBatch 1088 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1104 flat_1120)
      (short_batch_join (k := 16) flat_1136 flat_1152)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
