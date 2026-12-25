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

/-! # Packed endpoint checks for centers 3585 through 3648 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3585 through 3600 from the shared integer table. -/
private theorem flat_3600 : shortBatch 3584 16 = true := by
  decide +kernel

/-- Verify centers 3601 through 3616 from the shared integer table. -/
private theorem flat_3616 : shortBatch 3600 16 = true := by
  decide +kernel

/-- Verify centers 3617 through 3632 from the shared integer table. -/
private theorem flat_3632 : shortBatch 3616 16 = true := by
  decide +kernel

/-- Verify centers 3633 through 3648 from the shared integer table. -/
private theorem flat_3648 : shortBatch 3632 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3648 : shortBatch 3584 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3600 flat_3616)
      (short_batch_join (k := 16) flat_3632 flat_3648)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
