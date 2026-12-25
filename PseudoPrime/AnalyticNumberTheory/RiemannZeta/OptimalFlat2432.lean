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

/-! # Packed endpoint checks for centers 2369 through 2432 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2369 through 2384 from the shared integer table. -/
private theorem flat_2384 : shortBatch 2368 16 = true := by
  decide +kernel

/-- Verify centers 2385 through 2400 from the shared integer table. -/
private theorem flat_2400 : shortBatch 2384 16 = true := by
  decide +kernel

/-- Verify centers 2401 through 2416 from the shared integer table. -/
private theorem flat_2416 : shortBatch 2400 16 = true := by
  decide +kernel

/-- Verify centers 2417 through 2432 from the shared integer table. -/
private theorem flat_2432 : shortBatch 2416 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2432 : shortBatch 2368 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2384 flat_2400)
      (short_batch_join (k := 16) flat_2416 flat_2432)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
