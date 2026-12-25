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

/-! # Packed endpoint checks for centers 3649 through 3712 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3649 through 3664 from the shared integer table. -/
private theorem flat_3664 : shortBatch 3648 16 = true := by
  decide +kernel

/-- Verify centers 3665 through 3680 from the shared integer table. -/
private theorem flat_3680 : shortBatch 3664 16 = true := by
  decide +kernel

/-- Verify centers 3681 through 3696 from the shared integer table. -/
private theorem flat_3696 : shortBatch 3680 16 = true := by
  decide +kernel

/-- Verify centers 3697 through 3712 from the shared integer table. -/
private theorem flat_3712 : shortBatch 3696 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3712 : shortBatch 3648 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3664 flat_3680)
      (short_batch_join (k := 16) flat_3696 flat_3712)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
