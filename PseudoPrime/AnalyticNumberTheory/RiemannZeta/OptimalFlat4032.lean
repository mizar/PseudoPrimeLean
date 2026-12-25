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

/-! # Packed endpoint checks for centers 3969 through 4032 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3969 through 3984 from the shared integer table. -/
private theorem flat_3984 : shortBatch 3968 16 = true := by
  decide +kernel

/-- Verify centers 3985 through 4000 from the shared integer table. -/
private theorem flat_4000 : shortBatch 3984 16 = true := by
  decide +kernel

/-- Verify centers 4001 through 4016 from the shared integer table. -/
private theorem flat_4016 : shortBatch 4000 16 = true := by
  decide +kernel

/-- Verify centers 4017 through 4032 from the shared integer table. -/
private theorem flat_4032 : shortBatch 4016 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4032 : shortBatch 3968 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3984 flat_4000)
      (short_batch_join (k := 16) flat_4016 flat_4032)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
