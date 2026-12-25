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

/-! # Packed endpoint checks for centers 4097 through 4160 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4097 through 4112 from the shared integer table. -/
private theorem flat_4112 : shortBatch 4096 16 = true := by
  decide +kernel

/-- Verify centers 4113 through 4128 from the shared integer table. -/
private theorem flat_4128 : shortBatch 4112 16 = true := by
  decide +kernel

/-- Verify centers 4129 through 4144 from the shared integer table. -/
private theorem flat_4144 : shortBatch 4128 16 = true := by
  decide +kernel

/-- Verify centers 4145 through 4160 from the shared integer table. -/
private theorem flat_4160 : shortBatch 4144 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4160 : shortBatch 4096 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4112 flat_4128)
      (short_batch_join (k := 16) flat_4144 flat_4160)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
