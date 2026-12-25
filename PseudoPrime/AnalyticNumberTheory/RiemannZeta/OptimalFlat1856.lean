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

/-! # Packed endpoint checks for centers 1793 through 1856 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1793 through 1808 from the shared integer table. -/
private theorem flat_1808 : shortBatch 1792 16 = true := by
  decide +kernel

/-- Verify centers 1809 through 1824 from the shared integer table. -/
private theorem flat_1824 : shortBatch 1808 16 = true := by
  decide +kernel

/-- Verify centers 1825 through 1840 from the shared integer table. -/
private theorem flat_1840 : shortBatch 1824 16 = true := by
  decide +kernel

/-- Verify centers 1841 through 1856 from the shared integer table. -/
private theorem flat_1856 : shortBatch 1840 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1856 : shortBatch 1792 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1808 flat_1824)
      (short_batch_join (k := 16) flat_1840 flat_1856)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
