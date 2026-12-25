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

/-! # Packed endpoint checks for centers 3841 through 3904 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3841 through 3856 from the shared integer table. -/
private theorem flat_3856 : shortBatch 3840 16 = true := by
  decide +kernel

/-- Verify centers 3857 through 3872 from the shared integer table. -/
private theorem flat_3872 : shortBatch 3856 16 = true := by
  decide +kernel

/-- Verify centers 3873 through 3888 from the shared integer table. -/
private theorem flat_3888 : shortBatch 3872 16 = true := by
  decide +kernel

/-- Verify centers 3889 through 3904 from the shared integer table. -/
private theorem flat_3904 : shortBatch 3888 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3904 : shortBatch 3840 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3856 flat_3872)
      (short_batch_join (k := 16) flat_3888 flat_3904)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
