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

/-! # Packed endpoint checks for centers 4801 through 4864 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4801 through 4816 from the shared integer table. -/
private theorem flat_4816 : shortBatch 4800 16 = true := by
  decide +kernel

/-- Verify centers 4817 through 4832 from the shared integer table. -/
private theorem flat_4832 : shortBatch 4816 16 = true := by
  decide +kernel

/-- Verify centers 4833 through 4848 from the shared integer table. -/
private theorem flat_4848 : shortBatch 4832 16 = true := by
  decide +kernel

/-- Verify centers 4849 through 4864 from the shared integer table. -/
private theorem flat_4864 : shortBatch 4848 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4864 : shortBatch 4800 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4816 flat_4832)
      (short_batch_join (k := 16) flat_4848 flat_4864)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
