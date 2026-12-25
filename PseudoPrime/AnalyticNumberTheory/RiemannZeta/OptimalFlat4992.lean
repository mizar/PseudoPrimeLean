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

/-! # Packed endpoint checks for centers 4929 through 4992 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 4929 through 4944 from the shared integer table. -/
private theorem flat_4944 : shortBatch 4928 16 = true := by
  decide +kernel

/-- Verify centers 4945 through 4960 from the shared integer table. -/
private theorem flat_4960 : shortBatch 4944 16 = true := by
  decide +kernel

/-- Verify centers 4961 through 4976 from the shared integer table. -/
private theorem flat_4976 : shortBatch 4960 16 = true := by
  decide +kernel

/-- Verify centers 4977 through 4992 from the shared integer table. -/
private theorem flat_4992 : shortBatch 4976 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_4992 : shortBatch 4928 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_4944 flat_4960)
      (short_batch_join (k := 16) flat_4976 flat_4992)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
