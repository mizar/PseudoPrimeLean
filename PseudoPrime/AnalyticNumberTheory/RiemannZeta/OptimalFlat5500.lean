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

/-! # Packed endpoint checks for centers 5489 through 5500 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5489 through 5491 from the shared integer table. -/
private theorem flat_5491 : shortBatch 5488 3 = true := by
  decide +kernel

/-- Verify centers 5492 through 5494 from the shared integer table. -/
private theorem flat_5494 : shortBatch 5491 3 = true := by
  decide +kernel

/-- Verify centers 5495 through 5497 from the shared integer table. -/
private theorem flat_5497 : shortBatch 5494 3 = true := by
  decide +kernel

/-- Verify centers 5498 through 5500 from the shared integer table. -/
private theorem flat_5500 : shortBatch 5497 3 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5500 : shortBatch 5488 12 = true := by
  exact
    short_batch_join (j := 6) (k := 6) (short_batch_join (k := 3) flat_5491 flat_5494)
      (short_batch_join (k := 3) flat_5497 flat_5500)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
