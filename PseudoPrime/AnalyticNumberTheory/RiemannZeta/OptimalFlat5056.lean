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

/-! # Packed endpoint checks for centers 4993 through 5056 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4993 through 5008 from the shared integer table. -/
private theorem flat_5008 : shortBatch 4992 16 = true := by
  decide +kernel

/-- Verify centers 5009 through 5024 from the shared integer table. -/
private theorem flat_5024 : shortBatch 5008 16 = true := by
  decide +kernel

/-- Verify centers 5025 through 5040 from the shared integer table. -/
private theorem flat_5040 : shortBatch 5024 16 = true := by
  decide +kernel

/-- Verify centers 5041 through 5056 from the shared integer table. -/
private theorem flat_5056 : shortBatch 5040 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_5056 : shortBatch 4992 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_5008 flat_5024)
      (short_batch_join (k := 16) flat_5040 flat_5056)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
