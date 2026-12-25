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

/-! # Packed endpoint checks for centers 577 through 640 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 577 through 592 from the shared integer table. -/
private theorem flat_592 : shortBatch 576 16 = true := by
  decide +kernel

/-- Verify centers 593 through 608 from the shared integer table. -/
private theorem flat_608 : shortBatch 592 16 = true := by
  decide +kernel

/-- Verify centers 609 through 624 from the shared integer table. -/
private theorem flat_624 : shortBatch 608 16 = true := by
  decide +kernel

/-- Verify centers 625 through 640 from the shared integer table. -/
private theorem flat_640 : shortBatch 624 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_640 : shortBatch 576 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_592 flat_608)
      (short_batch_join (k := 16) flat_624 flat_640)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
