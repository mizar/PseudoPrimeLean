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

/-! # Packed endpoint checks for centers 1601 through 1664 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1601 through 1616 from the shared integer table. -/
private theorem flat_1616 : shortBatch 1600 16 = true := by
  decide +kernel

/-- Verify centers 1617 through 1632 from the shared integer table. -/
private theorem flat_1632 : shortBatch 1616 16 = true := by
  decide +kernel

/-- Verify centers 1633 through 1648 from the shared integer table. -/
private theorem flat_1648 : shortBatch 1632 16 = true := by
  decide +kernel

/-- Verify centers 1649 through 1664 from the shared integer table. -/
private theorem flat_1664 : shortBatch 1648 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1664 : shortBatch 1600 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1616 flat_1632)
      (short_batch_join (k := 16) flat_1648 flat_1664)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
