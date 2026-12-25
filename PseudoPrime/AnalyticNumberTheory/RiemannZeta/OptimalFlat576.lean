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

/-! # Packed endpoint checks for centers 513 through 576 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 513 through 528 from the shared integer table. -/
private theorem flat_528 : shortBatch 512 16 = true := by
  decide +kernel

/-- Verify centers 529 through 544 from the shared integer table. -/
private theorem flat_544 : shortBatch 528 16 = true := by
  decide +kernel

/-- Verify centers 545 through 560 from the shared integer table. -/
private theorem flat_560 : shortBatch 544 16 = true := by
  decide +kernel

/-- Verify centers 561 through 576 from the shared integer table. -/
private theorem flat_576 : shortBatch 560 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_576 : shortBatch 512 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_528 flat_544)
      (short_batch_join (k := 16) flat_560 flat_576)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
