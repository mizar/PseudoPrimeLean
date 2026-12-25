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

/-! # Packed endpoint checks for centers 3201 through 3264 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3201 through 3216 from the shared integer table. -/
private theorem flat_3216 : shortBatch 3200 16 = true := by
  decide +kernel

/-- Verify centers 3217 through 3232 from the shared integer table. -/
private theorem flat_3232 : shortBatch 3216 16 = true := by
  decide +kernel

/-- Verify centers 3233 through 3248 from the shared integer table. -/
private theorem flat_3248 : shortBatch 3232 16 = true := by
  decide +kernel

/-- Verify centers 3249 through 3264 from the shared integer table. -/
private theorem flat_3264 : shortBatch 3248 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3264 : shortBatch 3200 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3216 flat_3232)
      (short_batch_join (k := 16) flat_3248 flat_3264)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
