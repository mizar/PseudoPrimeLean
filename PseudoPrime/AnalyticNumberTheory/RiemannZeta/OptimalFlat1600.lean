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

/-! # Packed endpoint checks for centers 1537 through 1600 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1537 through 1552 from the shared integer table. -/
private theorem flat_1552 : shortBatch 1536 16 = true := by
  decide +kernel

/-- Verify centers 1553 through 1568 from the shared integer table. -/
private theorem flat_1568 : shortBatch 1552 16 = true := by
  decide +kernel

/-- Verify centers 1569 through 1584 from the shared integer table. -/
private theorem flat_1584 : shortBatch 1568 16 = true := by
  decide +kernel

/-- Verify centers 1585 through 1600 from the shared integer table. -/
private theorem flat_1600 : shortBatch 1584 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1600 : shortBatch 1536 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1552 flat_1568)
      (short_batch_join (k := 16) flat_1584 flat_1600)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
