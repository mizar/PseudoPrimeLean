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

/-! # Packed endpoint checks for centers 833 through 896 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 833 through 848 from the shared integer table. -/
private theorem flat_848 : shortBatch 832 16 = true := by
  decide +kernel

/-- Verify centers 849 through 864 from the shared integer table. -/
private theorem flat_864 : shortBatch 848 16 = true := by
  decide +kernel

/-- Verify centers 865 through 880 from the shared integer table. -/
private theorem flat_880 : shortBatch 864 16 = true := by
  decide +kernel

/-- Verify centers 881 through 896 from the shared integer table. -/
private theorem flat_896 : shortBatch 880 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_896 : shortBatch 832 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_848 flat_864)
      (short_batch_join (k := 16) flat_880 flat_896)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
