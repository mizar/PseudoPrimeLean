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

/-! # Packed endpoint checks for centers 1985 through 2048 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 1985 through 2000 from the shared integer table. -/
private theorem flat_2000 : shortBatch 1984 16 = true := by
  decide +kernel

/-- Verify centers 2001 through 2016 from the shared integer table. -/
private theorem flat_2016 : shortBatch 2000 16 = true := by
  decide +kernel

/-- Verify centers 2017 through 2032 from the shared integer table. -/
private theorem flat_2032 : shortBatch 2016 16 = true := by
  decide +kernel

/-- Verify centers 2033 through 2048 from the shared integer table. -/
private theorem flat_2048 : shortBatch 2032 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2048 : shortBatch 1984 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2000 flat_2016)
      (short_batch_join (k := 16) flat_2032 flat_2048)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
