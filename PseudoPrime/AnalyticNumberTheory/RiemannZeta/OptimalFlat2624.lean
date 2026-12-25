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

/-! # Packed endpoint checks for centers 2561 through 2624 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2561 through 2576 from the shared integer table. -/
private theorem flat_2576 : shortBatch 2560 16 = true := by
  decide +kernel

/-- Verify centers 2577 through 2592 from the shared integer table. -/
private theorem flat_2592 : shortBatch 2576 16 = true := by
  decide +kernel

/-- Verify centers 2593 through 2608 from the shared integer table. -/
private theorem flat_2608 : shortBatch 2592 16 = true := by
  decide +kernel

/-- Verify centers 2609 through 2624 from the shared integer table. -/
private theorem flat_2624 : shortBatch 2608 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2624 : shortBatch 2560 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2576 flat_2592)
      (short_batch_join (k := 16) flat_2608 flat_2624)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
