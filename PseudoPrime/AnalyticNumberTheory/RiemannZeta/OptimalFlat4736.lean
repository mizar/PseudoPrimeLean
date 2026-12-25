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

/-! # Packed endpoint checks for centers 4673 through 4736 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4673 through 4688 from the shared integer table. -/
private theorem flat_4688 : shortBatch 4672 16 = true := by
  decide +kernel

/-- Verify centers 4689 through 4704 from the shared integer table. -/
private theorem flat_4704 : shortBatch 4688 16 = true := by
  decide +kernel

/-- Verify centers 4705 through 4720 from the shared integer table. -/
private theorem flat_4720 : shortBatch 4704 16 = true := by
  decide +kernel

/-- Verify centers 4721 through 4736 from the shared integer table. -/
private theorem flat_4736 : shortBatch 4720 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4736 : shortBatch 4672 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4688 flat_4704)
      (short_batch_join (k := 16) flat_4720 flat_4736)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
