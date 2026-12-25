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

/-! # Packed endpoint checks for centers 1729 through 1792 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1729 through 1744 from the shared integer table. -/
private theorem flat_1744 : shortBatch 1728 16 = true := by
  decide +kernel

/-- Verify centers 1745 through 1760 from the shared integer table. -/
private theorem flat_1760 : shortBatch 1744 16 = true := by
  decide +kernel

/-- Verify centers 1761 through 1776 from the shared integer table. -/
private theorem flat_1776 : shortBatch 1760 16 = true := by
  decide +kernel

/-- Verify centers 1777 through 1792 from the shared integer table. -/
private theorem flat_1792 : shortBatch 1776 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1792 : shortBatch 1728 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1744 flat_1760)
      (short_batch_join (k := 16) flat_1776 flat_1792)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
