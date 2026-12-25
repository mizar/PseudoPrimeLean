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

/-! # Packed endpoint checks for centers 4481 through 4544 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4481 through 4496 from the shared integer table. -/
private theorem flat_4496 : shortBatch 4480 16 = true := by
  decide +kernel

/-- Verify centers 4497 through 4512 from the shared integer table. -/
private theorem flat_4512 : shortBatch 4496 16 = true := by
  decide +kernel

/-- Verify centers 4513 through 4528 from the shared integer table. -/
private theorem flat_4528 : shortBatch 4512 16 = true := by
  decide +kernel

/-- Verify centers 4529 through 4544 from the shared integer table. -/
private theorem flat_4544 : shortBatch 4528 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4544 : shortBatch 4480 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4496 flat_4512)
      (short_batch_join (k := 16) flat_4528 flat_4544)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
