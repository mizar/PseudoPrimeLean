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

/-! # Packed endpoint checks for centers 3777 through 3840 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3777 through 3792 from the shared integer table. -/
private theorem flat_3792 : shortBatch 3776 16 = true := by
  decide +kernel

/-- Verify centers 3793 through 3808 from the shared integer table. -/
private theorem flat_3808 : shortBatch 3792 16 = true := by
  decide +kernel

/-- Verify centers 3809 through 3824 from the shared integer table. -/
private theorem flat_3824 : shortBatch 3808 16 = true := by
  decide +kernel

/-- Verify centers 3825 through 3840 from the shared integer table. -/
private theorem flat_3840 : shortBatch 3824 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3840 : shortBatch 3776 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3792 flat_3808)
      (short_batch_join (k := 16) flat_3824 flat_3840)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
