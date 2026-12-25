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

/-! # Packed endpoint checks for centers 1473 through 1536 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1473 through 1488 from the shared integer table. -/
private theorem flat_1488 : shortBatch 1472 16 = true := by
  decide +kernel

/-- Verify centers 1489 through 1504 from the shared integer table. -/
private theorem flat_1504 : shortBatch 1488 16 = true := by
  decide +kernel

/-- Verify centers 1505 through 1520 from the shared integer table. -/
private theorem flat_1520 : shortBatch 1504 16 = true := by
  decide +kernel

/-- Verify centers 1521 through 1536 from the shared integer table. -/
private theorem flat_1536 : shortBatch 1520 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1536 : shortBatch 1472 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1488 flat_1504)
      (short_batch_join (k := 16) flat_1520 flat_1536)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
