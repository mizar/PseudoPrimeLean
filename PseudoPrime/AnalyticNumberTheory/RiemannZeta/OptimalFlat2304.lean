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

/-! # Packed endpoint checks for centers 2241 through 2304 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2241 through 2256 from the shared integer table. -/
private theorem flat_2256 : shortBatch 2240 16 = true := by
  decide +kernel

/-- Verify centers 2257 through 2272 from the shared integer table. -/
private theorem flat_2272 : shortBatch 2256 16 = true := by
  decide +kernel

/-- Verify centers 2273 through 2288 from the shared integer table. -/
private theorem flat_2288 : shortBatch 2272 16 = true := by
  decide +kernel

/-- Verify centers 2289 through 2304 from the shared integer table. -/
private theorem flat_2304 : shortBatch 2288 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2304 : shortBatch 2240 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2256 flat_2272)
      (short_batch_join (k := 16) flat_2288 flat_2304)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
