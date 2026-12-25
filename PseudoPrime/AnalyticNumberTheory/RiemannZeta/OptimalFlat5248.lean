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

/-! # Packed endpoint checks for centers 5185 through 5248 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5185 through 5200 from the shared integer table. -/
private theorem flat_5200 : shortBatch 5184 16 = true := by
  decide +kernel

/-- Verify centers 5201 through 5216 from the shared integer table. -/
private theorem flat_5216 : shortBatch 5200 16 = true := by
  decide +kernel

/-- Verify centers 5217 through 5232 from the shared integer table. -/
private theorem flat_5232 : shortBatch 5216 16 = true := by
  decide +kernel

/-- Verify centers 5233 through 5248 from the shared integer table. -/
private theorem flat_5248 : shortBatch 5232 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5248 : shortBatch 5184 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5200 flat_5216)
      (short_batch_join (k := 16) flat_5232 flat_5248)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
