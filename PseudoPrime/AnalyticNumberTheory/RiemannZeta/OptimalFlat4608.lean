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

/-! # Packed endpoint checks for centers 4545 through 4608 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4545 through 4560 from the shared integer table. -/
private theorem flat_4560 : shortBatch 4544 16 = true := by
  decide +kernel

/-- Verify centers 4561 through 4576 from the shared integer table. -/
private theorem flat_4576 : shortBatch 4560 16 = true := by
  decide +kernel

/-- Verify centers 4577 through 4592 from the shared integer table. -/
private theorem flat_4592 : shortBatch 4576 16 = true := by
  decide +kernel

/-- Verify centers 4593 through 4608 from the shared integer table. -/
private theorem flat_4608 : shortBatch 4592 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4608 : shortBatch 4544 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4560 flat_4576)
      (short_batch_join (k := 16) flat_4592 flat_4608)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
