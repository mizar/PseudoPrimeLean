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

/-! # Packed endpoint checks for centers 3073 through 3136 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3073 through 3088 from the shared integer table. -/
private theorem flat_3088 : shortBatch 3072 16 = true := by
  decide +kernel

/-- Verify centers 3089 through 3104 from the shared integer table. -/
private theorem flat_3104 : shortBatch 3088 16 = true := by
  decide +kernel

/-- Verify centers 3105 through 3120 from the shared integer table. -/
private theorem flat_3120 : shortBatch 3104 16 = true := by
  decide +kernel

/-- Verify centers 3121 through 3136 from the shared integer table. -/
private theorem flat_3136 : shortBatch 3120 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3136 : shortBatch 3072 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3088 flat_3104)
      (short_batch_join (k := 16) flat_3120 flat_3136)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
