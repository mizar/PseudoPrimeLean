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

/-! # Packed endpoint checks for centers 2753 through 2816 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 2753 through 2768 from the shared integer table. -/
private theorem flat_2768 : shortBatch 2752 16 = true := by
  decide +kernel

/-- Verify centers 2769 through 2784 from the shared integer table. -/
private theorem flat_2784 : shortBatch 2768 16 = true := by
  decide +kernel

/-- Verify centers 2785 through 2800 from the shared integer table. -/
private theorem flat_2800 : shortBatch 2784 16 = true := by
  decide +kernel

/-- Verify centers 2801 through 2816 from the shared integer table. -/
private theorem flat_2816 : shortBatch 2800 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_2816 : shortBatch 2752 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_2768 flat_2784)
      (short_batch_join (k := 16) flat_2800 flat_2816)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
