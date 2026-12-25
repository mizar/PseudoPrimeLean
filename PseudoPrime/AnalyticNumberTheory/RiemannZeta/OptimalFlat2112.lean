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

/-! # Packed endpoint checks for centers 2049 through 2112 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2049 through 2064 from the shared integer table. -/
private theorem flat_2064 : shortBatch 2048 16 = true := by
  decide +kernel

/-- Verify centers 2065 through 2080 from the shared integer table. -/
private theorem flat_2080 : shortBatch 2064 16 = true := by
  decide +kernel

/-- Verify centers 2081 through 2096 from the shared integer table. -/
private theorem flat_2096 : shortBatch 2080 16 = true := by
  decide +kernel

/-- Verify centers 2097 through 2112 from the shared integer table. -/
private theorem flat_2112 : shortBatch 2096 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2112 : shortBatch 2048 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2064 flat_2080)
      (short_batch_join (k := 16) flat_2096 flat_2112)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
