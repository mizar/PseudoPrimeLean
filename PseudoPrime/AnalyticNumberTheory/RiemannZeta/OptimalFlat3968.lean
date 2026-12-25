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

/-! # Packed endpoint checks for centers 3905 through 3968 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3905 through 3920 from the shared integer table. -/
private theorem flat_3920 : shortBatch 3904 16 = true := by
  decide +kernel

/-- Verify centers 3921 through 3936 from the shared integer table. -/
private theorem flat_3936 : shortBatch 3920 16 = true := by
  decide +kernel

/-- Verify centers 3937 through 3952 from the shared integer table. -/
private theorem flat_3952 : shortBatch 3936 16 = true := by
  decide +kernel

/-- Verify centers 3953 through 3968 from the shared integer table. -/
private theorem flat_3968 : shortBatch 3952 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3968 : shortBatch 3904 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3920 flat_3936)
      (short_batch_join (k := 16) flat_3952 flat_3968)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
