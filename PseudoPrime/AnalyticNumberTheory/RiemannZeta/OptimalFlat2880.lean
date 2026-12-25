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

/-! # Packed endpoint checks for centers 2817 through 2880 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2817 through 2832 from the shared integer table. -/
private theorem flat_2832 : shortBatch 2816 16 = true := by
  decide +kernel

/-- Verify centers 2833 through 2848 from the shared integer table. -/
private theorem flat_2848 : shortBatch 2832 16 = true := by
  decide +kernel

/-- Verify centers 2849 through 2864 from the shared integer table. -/
private theorem flat_2864 : shortBatch 2848 16 = true := by
  decide +kernel

/-- Verify centers 2865 through 2880 from the shared integer table. -/
private theorem flat_2880 : shortBatch 2864 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2880 : shortBatch 2816 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2832 flat_2848)
      (short_batch_join (k := 16) flat_2864 flat_2880)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
