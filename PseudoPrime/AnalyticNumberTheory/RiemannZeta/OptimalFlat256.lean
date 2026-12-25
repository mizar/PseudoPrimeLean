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

/-! # Packed endpoint checks for centers 129 through 256 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 129 through 160 from the shared integer table. -/
private theorem flat_160 : shortBatch 128 32 = true := by
  decide +kernel

/-- Verify centers 161 through 192 from the shared integer table. -/
private theorem flat_192 : shortBatch 160 32 = true := by
  decide +kernel

/-- Verify centers 193 through 224 from the shared integer table. -/
private theorem flat_224 : shortBatch 192 32 = true := by
  decide +kernel

/-- Verify centers 225 through 256 from the shared integer table. -/
private theorem flat_256 : shortBatch 224 32 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_256 : shortBatch 128 128 = true := by
  exact
    short_batch_join (j := 64) (k := 64) (short_batch_join (k := 32) flat_160 flat_192)
      (short_batch_join (k := 32) flat_224 flat_256)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
