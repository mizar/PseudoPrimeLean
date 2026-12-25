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

/-! # Packed endpoint checks for centers 4417 through 4480 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4417 through 4432 from the shared integer table. -/
private theorem flat_4432 : shortBatch 4416 16 = true := by
  decide +kernel

/-- Verify centers 4433 through 4448 from the shared integer table. -/
private theorem flat_4448 : shortBatch 4432 16 = true := by
  decide +kernel

/-- Verify centers 4449 through 4464 from the shared integer table. -/
private theorem flat_4464 : shortBatch 4448 16 = true := by
  decide +kernel

/-- Verify centers 4465 through 4480 from the shared integer table. -/
private theorem flat_4480 : shortBatch 4464 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4480 : shortBatch 4416 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4432 flat_4448)
      (short_batch_join (k := 16) flat_4464 flat_4480)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
