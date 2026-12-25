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

/-! # Packed endpoint checks for centers 4865 through 4928 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4865 through 4880 from the shared integer table. -/
private theorem flat_4880 : shortBatch 4864 16 = true := by
  decide +kernel

/-- Verify centers 4881 through 4896 from the shared integer table. -/
private theorem flat_4896 : shortBatch 4880 16 = true := by
  decide +kernel

/-- Verify centers 4897 through 4912 from the shared integer table. -/
private theorem flat_4912 : shortBatch 4896 16 = true := by
  decide +kernel

/-- Verify centers 4913 through 4928 from the shared integer table. -/
private theorem flat_4928 : shortBatch 4912 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4928 : shortBatch 4864 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4880 flat_4896)
      (short_batch_join (k := 16) flat_4912 flat_4928)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
