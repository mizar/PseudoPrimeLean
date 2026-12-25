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

/-! # Packed endpoint checks for centers 4737 through 4800 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4737 through 4752 from the shared integer table. -/
private theorem flat_4752 : shortBatch 4736 16 = true := by
  decide +kernel

/-- Verify centers 4753 through 4768 from the shared integer table. -/
private theorem flat_4768 : shortBatch 4752 16 = true := by
  decide +kernel

/-- Verify centers 4769 through 4784 from the shared integer table. -/
private theorem flat_4784 : shortBatch 4768 16 = true := by
  decide +kernel

/-- Verify centers 4785 through 4800 from the shared integer table. -/
private theorem flat_4800 : shortBatch 4784 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4800 : shortBatch 4736 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4752 flat_4768)
      (short_batch_join (k := 16) flat_4784 flat_4800)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
