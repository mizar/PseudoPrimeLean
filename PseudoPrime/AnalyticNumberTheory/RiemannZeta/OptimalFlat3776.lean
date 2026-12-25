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

/-! # Packed endpoint checks for centers 3713 through 3776 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3713 through 3728 from the shared integer table. -/
private theorem flat_3728 : shortBatch 3712 16 = true := by
  decide +kernel

/-- Verify centers 3729 through 3744 from the shared integer table. -/
private theorem flat_3744 : shortBatch 3728 16 = true := by
  decide +kernel

/-- Verify centers 3745 through 3760 from the shared integer table. -/
private theorem flat_3760 : shortBatch 3744 16 = true := by
  decide +kernel

/-- Verify centers 3761 through 3776 from the shared integer table. -/
private theorem flat_3776 : shortBatch 3760 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3776 : shortBatch 3712 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3728 flat_3744)
      (short_batch_join (k := 16) flat_3760 flat_3776)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
