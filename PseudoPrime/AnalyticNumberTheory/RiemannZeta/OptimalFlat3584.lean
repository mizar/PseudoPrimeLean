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

/-! # Packed endpoint checks for centers 3521 through 3584 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 3521 through 3536 from the shared integer table. -/
private theorem flat_3536 : shortBatch 3520 16 = true := by
  decide +kernel

/-- Verify centers 3537 through 3552 from the shared integer table. -/
private theorem flat_3552 : shortBatch 3536 16 = true := by
  decide +kernel

/-- Verify centers 3553 through 3568 from the shared integer table. -/
private theorem flat_3568 : shortBatch 3552 16 = true := by
  decide +kernel

/-- Verify centers 3569 through 3584 from the shared integer table. -/
private theorem flat_3584 : shortBatch 3568 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_3584 : shortBatch 3520 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_3536 flat_3552)
      (short_batch_join (k := 16) flat_3568 flat_3584)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
