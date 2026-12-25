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

/-! # Packed endpoint checks for centers 2177 through 2240 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2177 through 2192 from the shared integer table. -/
private theorem flat_2192 : shortBatch 2176 16 = true := by
  decide +kernel

/-- Verify centers 2193 through 2208 from the shared integer table. -/
private theorem flat_2208 : shortBatch 2192 16 = true := by
  decide +kernel

/-- Verify centers 2209 through 2224 from the shared integer table. -/
private theorem flat_2224 : shortBatch 2208 16 = true := by
  decide +kernel

/-- Verify centers 2225 through 2240 from the shared integer table. -/
private theorem flat_2240 : shortBatch 2224 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2240 : shortBatch 2176 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2192 flat_2208)
      (short_batch_join (k := 16) flat_2224 flat_2240)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
