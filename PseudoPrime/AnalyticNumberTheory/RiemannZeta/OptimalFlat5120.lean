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

/-! # Packed endpoint checks for centers 5057 through 5120 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 5057 through 5072 from the shared integer table. -/
private theorem flat_5072 : shortBatch 5056 16 = true := by
  decide +kernel

/-- Verify centers 5073 through 5088 from the shared integer table. -/
private theorem flat_5088 : shortBatch 5072 16 = true := by
  decide +kernel

/-- Verify centers 5089 through 5104 from the shared integer table. -/
private theorem flat_5104 : shortBatch 5088 16 = true := by
  decide +kernel

/-- Verify centers 5105 through 5120 from the shared integer table. -/
private theorem flat_5120 : shortBatch 5104 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5120 : shortBatch 5056 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5072 flat_5088)
      (short_batch_join (k := 16) flat_5104 flat_5120)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
