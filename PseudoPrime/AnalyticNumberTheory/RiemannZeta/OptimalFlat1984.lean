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

/-! # Packed endpoint checks for centers 1921 through 1984 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1921 through 1936 from the shared integer table. -/
private theorem flat_1936 : shortBatch 1920 16 = true := by
  decide +kernel

/-- Verify centers 1937 through 1952 from the shared integer table. -/
private theorem flat_1952 : shortBatch 1936 16 = true := by
  decide +kernel

/-- Verify centers 1953 through 1968 from the shared integer table. -/
private theorem flat_1968 : shortBatch 1952 16 = true := by
  decide +kernel

/-- Verify centers 1969 through 1984 from the shared integer table. -/
private theorem flat_1984 : shortBatch 1968 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_1984 : shortBatch 1920 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_1936 flat_1952)
      (short_batch_join (k := 16) flat_1968 flat_1984)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
