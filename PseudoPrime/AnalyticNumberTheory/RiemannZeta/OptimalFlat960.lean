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

/-! # Packed endpoint checks for centers 897 through 960 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 897 through 912 from the shared integer table. -/
private theorem flat_912 : shortBatch 896 16 = true := by
  decide +kernel

/-- Verify centers 913 through 928 from the shared integer table. -/
private theorem flat_928 : shortBatch 912 16 = true := by
  decide +kernel

/-- Verify centers 929 through 944 from the shared integer table. -/
private theorem flat_944 : shortBatch 928 16 = true := by
  decide +kernel

/-- Verify centers 945 through 960 from the shared integer table. -/
private theorem flat_960 : shortBatch 944 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_960 : shortBatch 896 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_912 flat_928)
      (short_batch_join (k := 16) flat_944 flat_960)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
