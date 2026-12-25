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

/-! # Packed endpoint checks for centers 2497 through 2560 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2497 through 2512 from the shared integer table. -/
private theorem flat_2512 : shortBatch 2496 16 = true := by
  decide +kernel

/-- Verify centers 2513 through 2528 from the shared integer table. -/
private theorem flat_2528 : shortBatch 2512 16 = true := by
  decide +kernel

/-- Verify centers 2529 through 2544 from the shared integer table. -/
private theorem flat_2544 : shortBatch 2528 16 = true := by
  decide +kernel

/-- Verify centers 2545 through 2560 from the shared integer table. -/
private theorem flat_2560 : shortBatch 2544 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2560 : shortBatch 2496 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2512 flat_2528)
      (short_batch_join (k := 16) flat_2544 flat_2560)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
