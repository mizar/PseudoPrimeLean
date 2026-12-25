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

/-! # Packed endpoint checks for centers 2881 through 2944 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2881 through 2896 from the shared integer table. -/
private theorem flat_2896 : shortBatch 2880 16 = true := by
  decide +kernel

/-- Verify centers 2897 through 2912 from the shared integer table. -/
private theorem flat_2912 : shortBatch 2896 16 = true := by
  decide +kernel

/-- Verify centers 2913 through 2928 from the shared integer table. -/
private theorem flat_2928 : shortBatch 2912 16 = true := by
  decide +kernel

/-- Verify centers 2929 through 2944 from the shared integer table. -/
private theorem flat_2944 : shortBatch 2928 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2944 : shortBatch 2880 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2896 flat_2912)
      (short_batch_join (k := 16) flat_2928 flat_2944)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
