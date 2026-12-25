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

/-! # Packed endpoint checks for centers 4609 through 4672 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4609 through 4624 from the shared integer table. -/
private theorem flat_4624 : shortBatch 4608 16 = true := by
  decide +kernel

/-- Verify centers 4625 through 4640 from the shared integer table. -/
private theorem flat_4640 : shortBatch 4624 16 = true := by
  decide +kernel

/-- Verify centers 4641 through 4656 from the shared integer table. -/
private theorem flat_4656 : shortBatch 4640 16 = true := by
  decide +kernel

/-- Verify centers 4657 through 4672 from the shared integer table. -/
private theorem flat_4672 : shortBatch 4656 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4672 : shortBatch 4608 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4624 flat_4640)
      (short_batch_join (k := 16) flat_4656 flat_4672)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
