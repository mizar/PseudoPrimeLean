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

/-! # Packed endpoint checks for centers 1025 through 1088 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1025 through 1040 from the shared integer table. -/
private theorem flat_1040 : shortBatch 1024 16 = true := by
  decide +kernel

/-- Verify centers 1041 through 1056 from the shared integer table. -/
private theorem flat_1056 : shortBatch 1040 16 = true := by
  decide +kernel

/-- Verify centers 1057 through 1072 from the shared integer table. -/
private theorem flat_1072 : shortBatch 1056 16 = true := by
  decide +kernel

/-- Verify centers 1073 through 1088 from the shared integer table. -/
private theorem flat_1088 : shortBatch 1072 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1088 : shortBatch 1024 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1040 flat_1056)
      (short_batch_join (k := 16) flat_1072 flat_1088)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
