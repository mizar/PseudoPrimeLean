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

/-! # Packed endpoint checks for centers 2433 through 2496 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2433 through 2448 from the shared integer table. -/
private theorem flat_2448 : shortBatch 2432 16 = true := by
  decide +kernel

/-- Verify centers 2449 through 2464 from the shared integer table. -/
private theorem flat_2464 : shortBatch 2448 16 = true := by
  decide +kernel

/-- Verify centers 2465 through 2480 from the shared integer table. -/
private theorem flat_2480 : shortBatch 2464 16 = true := by
  decide +kernel

/-- Verify centers 2481 through 2496 from the shared integer table. -/
private theorem flat_2496 : shortBatch 2480 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2496 : shortBatch 2432 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2448 flat_2464)
      (short_batch_join (k := 16) flat_2480 flat_2496)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
