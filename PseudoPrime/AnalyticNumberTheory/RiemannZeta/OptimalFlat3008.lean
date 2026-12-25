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

/-! # Packed endpoint checks for centers 2945 through 3008 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2945 through 2960 from the shared integer table. -/
private theorem flat_2960 : shortBatch 2944 16 = true := by
  decide +kernel

/-- Verify centers 2961 through 2976 from the shared integer table. -/
private theorem flat_2976 : shortBatch 2960 16 = true := by
  decide +kernel

/-- Verify centers 2977 through 2992 from the shared integer table. -/
private theorem flat_2992 : shortBatch 2976 16 = true := by
  decide +kernel

/-- Verify centers 2993 through 3008 from the shared integer table. -/
private theorem flat_3008 : shortBatch 2992 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3008 : shortBatch 2944 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2960 flat_2976)
      (short_batch_join (k := 16) flat_2992 flat_3008)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
