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

/-! # Packed endpoint checks for centers 3457 through 3520 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3457 through 3472 from the shared integer table. -/
private theorem flat_3472 : shortBatch 3456 16 = true := by
  decide +kernel

/-- Verify centers 3473 through 3488 from the shared integer table. -/
private theorem flat_3488 : shortBatch 3472 16 = true := by
  decide +kernel

/-- Verify centers 3489 through 3504 from the shared integer table. -/
private theorem flat_3504 : shortBatch 3488 16 = true := by
  decide +kernel

/-- Verify centers 3505 through 3520 from the shared integer table. -/
private theorem flat_3520 : shortBatch 3504 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3520 : shortBatch 3456 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3472 flat_3488)
      (short_batch_join (k := 16) flat_3504 flat_3520)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
