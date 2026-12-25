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

/-! # Packed endpoint checks for centers 3009 through 3072 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3009 through 3024 from the shared integer table. -/
private theorem flat_3024 : shortBatch 3008 16 = true := by
  decide +kernel

/-- Verify centers 3025 through 3040 from the shared integer table. -/
private theorem flat_3040 : shortBatch 3024 16 = true := by
  decide +kernel

/-- Verify centers 3041 through 3056 from the shared integer table. -/
private theorem flat_3056 : shortBatch 3040 16 = true := by
  decide +kernel

/-- Verify centers 3057 through 3072 from the shared integer table. -/
private theorem flat_3072 : shortBatch 3056 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3072 : shortBatch 3008 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3024 flat_3040)
      (short_batch_join (k := 16) flat_3056 flat_3072)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
