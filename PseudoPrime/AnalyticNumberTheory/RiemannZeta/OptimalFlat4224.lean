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

/-! # Packed endpoint checks for centers 4161 through 4224 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4161 through 4176 from the shared integer table. -/
private theorem flat_4176 : shortBatch 4160 16 = true := by
  decide +kernel

/-- Verify centers 4177 through 4192 from the shared integer table. -/
private theorem flat_4192 : shortBatch 4176 16 = true := by
  decide +kernel

/-- Verify centers 4193 through 4208 from the shared integer table. -/
private theorem flat_4208 : shortBatch 4192 16 = true := by
  decide +kernel

/-- Verify centers 4209 through 4224 from the shared integer table. -/
private theorem flat_4224 : shortBatch 4208 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4224 : shortBatch 4160 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4176 flat_4192)
      (short_batch_join (k := 16) flat_4208 flat_4224)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
