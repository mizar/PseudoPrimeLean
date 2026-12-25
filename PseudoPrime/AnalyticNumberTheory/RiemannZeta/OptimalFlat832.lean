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

/-! # Packed endpoint checks for centers 769 through 832 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 769 through 784 from the shared integer table. -/
private theorem flat_784 : shortBatch 768 16 = true := by
  decide +kernel

/-- Verify centers 785 through 800 from the shared integer table. -/
private theorem flat_800 : shortBatch 784 16 = true := by
  decide +kernel

/-- Verify centers 801 through 816 from the shared integer table. -/
private theorem flat_816 : shortBatch 800 16 = true := by
  decide +kernel

/-- Verify centers 817 through 832 from the shared integer table. -/
private theorem flat_832 : shortBatch 816 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_832 : shortBatch 768 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_784 flat_800)
      (short_batch_join (k := 16) flat_816 flat_832)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
