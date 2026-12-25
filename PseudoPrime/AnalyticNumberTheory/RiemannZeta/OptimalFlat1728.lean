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

/-! # Packed endpoint checks for centers 1665 through 1728 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1665 through 1680 from the shared integer table. -/
private theorem flat_1680 : shortBatch 1664 16 = true := by
  decide +kernel

/-- Verify centers 1681 through 1696 from the shared integer table. -/
private theorem flat_1696 : shortBatch 1680 16 = true := by
  decide +kernel

/-- Verify centers 1697 through 1712 from the shared integer table. -/
private theorem flat_1712 : shortBatch 1696 16 = true := by
  decide +kernel

/-- Verify centers 1713 through 1728 from the shared integer table. -/
private theorem flat_1728 : shortBatch 1712 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1728 : shortBatch 1664 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1680 flat_1696)
      (short_batch_join (k := 16) flat_1712 flat_1728)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
