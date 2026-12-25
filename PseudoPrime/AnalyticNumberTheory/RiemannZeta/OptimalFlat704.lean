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

/-! # Packed endpoint checks for centers 641 through 704 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 641 through 656 from the shared integer table. -/
private theorem flat_656 : shortBatch 640 16 = true := by
  decide +kernel

/-- Verify centers 657 through 672 from the shared integer table. -/
private theorem flat_672 : shortBatch 656 16 = true := by
  decide +kernel

/-- Verify centers 673 through 688 from the shared integer table. -/
private theorem flat_688 : shortBatch 672 16 = true := by
  decide +kernel

/-- Verify centers 689 through 704 from the shared integer table. -/
private theorem flat_704 : shortBatch 688 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_704 : shortBatch 640 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_656 flat_672)
      (short_batch_join (k := 16) flat_688 flat_704)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
