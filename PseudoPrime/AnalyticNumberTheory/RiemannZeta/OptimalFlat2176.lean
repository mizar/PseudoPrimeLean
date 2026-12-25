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

/-! # Packed endpoint checks for centers 2113 through 2176 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2113 through 2128 from the shared integer table. -/
private theorem flat_2128 : shortBatch 2112 16 = true := by
  decide +kernel

/-- Verify centers 2129 through 2144 from the shared integer table. -/
private theorem flat_2144 : shortBatch 2128 16 = true := by
  decide +kernel

/-- Verify centers 2145 through 2160 from the shared integer table. -/
private theorem flat_2160 : shortBatch 2144 16 = true := by
  decide +kernel

/-- Verify centers 2161 through 2176 from the shared integer table. -/
private theorem flat_2176 : shortBatch 2160 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2176 : shortBatch 2112 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2128 flat_2144)
      (short_batch_join (k := 16) flat_2160 flat_2176)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
