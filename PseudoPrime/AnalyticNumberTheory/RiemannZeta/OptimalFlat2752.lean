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

/-! # Packed endpoint checks for centers 2689 through 2752 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2689 through 2704 from the shared integer table. -/
private theorem flat_2704 : shortBatch 2688 16 = true := by
  decide +kernel

/-- Verify centers 2705 through 2720 from the shared integer table. -/
private theorem flat_2720 : shortBatch 2704 16 = true := by
  decide +kernel

/-- Verify centers 2721 through 2736 from the shared integer table. -/
private theorem flat_2736 : shortBatch 2720 16 = true := by
  decide +kernel

/-- Verify centers 2737 through 2752 from the shared integer table. -/
private theorem flat_2752 : shortBatch 2736 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2752 : shortBatch 2688 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2704 flat_2720)
      (short_batch_join (k := 16) flat_2736 flat_2752)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
