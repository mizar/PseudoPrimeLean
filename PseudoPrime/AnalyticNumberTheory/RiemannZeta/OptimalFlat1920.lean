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

/-! # Packed endpoint checks for centers 1857 through 1920 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1857 through 1872 from the shared integer table. -/
private theorem flat_1872 : shortBatch 1856 16 = true := by
  decide +kernel

/-- Verify centers 1873 through 1888 from the shared integer table. -/
private theorem flat_1888 : shortBatch 1872 16 = true := by
  decide +kernel

/-- Verify centers 1889 through 1904 from the shared integer table. -/
private theorem flat_1904 : shortBatch 1888 16 = true := by
  decide +kernel

/-- Verify centers 1905 through 1920 from the shared integer table. -/
private theorem flat_1920 : shortBatch 1904 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1920 : shortBatch 1856 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1872 flat_1888)
      (short_batch_join (k := 16) flat_1904 flat_1920)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
