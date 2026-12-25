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

/-! # Packed endpoint checks for centers 2305 through 2368 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2305 through 2320 from the shared integer table. -/
private theorem flat_2320 : shortBatch 2304 16 = true := by
  decide +kernel

/-- Verify centers 2321 through 2336 from the shared integer table. -/
private theorem flat_2336 : shortBatch 2320 16 = true := by
  decide +kernel

/-- Verify centers 2337 through 2352 from the shared integer table. -/
private theorem flat_2352 : shortBatch 2336 16 = true := by
  decide +kernel

/-- Verify centers 2353 through 2368 from the shared integer table. -/
private theorem flat_2368 : shortBatch 2352 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2368 : shortBatch 2304 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2320 flat_2336)
      (short_batch_join (k := 16) flat_2352 flat_2368)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
