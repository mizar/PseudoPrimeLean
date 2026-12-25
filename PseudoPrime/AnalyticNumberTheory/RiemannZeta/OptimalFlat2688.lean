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

/-! # Packed endpoint checks for centers 2625 through 2688 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2625 through 2640 from the shared integer table. -/
private theorem flat_2640 : shortBatch 2624 16 = true := by
  decide +kernel

/-- Verify centers 2641 through 2656 from the shared integer table. -/
private theorem flat_2656 : shortBatch 2640 16 = true := by
  decide +kernel

/-- Verify centers 2657 through 2672 from the shared integer table. -/
private theorem flat_2672 : shortBatch 2656 16 = true := by
  decide +kernel

/-- Verify centers 2673 through 2688 from the shared integer table. -/
private theorem flat_2688 : shortBatch 2672 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2688 : shortBatch 2624 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2640 flat_2656)
      (short_batch_join (k := 16) flat_2672 flat_2688)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
