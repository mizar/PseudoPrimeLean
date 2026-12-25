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

/-! # Packed endpoint checks for centers 961 through 1024 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 961 through 976 from the shared integer table. -/
private theorem flat_976 : shortBatch 960 16 = true := by
  decide +kernel

/-- Verify centers 977 through 992 from the shared integer table. -/
private theorem flat_992 : shortBatch 976 16 = true := by
  decide +kernel

/-- Verify centers 993 through 1008 from the shared integer table. -/
private theorem flat_1008 : shortBatch 992 16 = true := by
  decide +kernel

/-- Verify centers 1009 through 1024 from the shared integer table. -/
private theorem flat_1024 : shortBatch 1008 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1024 : shortBatch 960 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_976 flat_992)
      (short_batch_join (k := 16) flat_1008 flat_1024)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
