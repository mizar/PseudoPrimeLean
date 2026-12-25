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

/-! # Packed endpoint checks for centers 705 through 768 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 705 through 720 from the shared integer table. -/
private theorem flat_720 : shortBatch 704 16 = true := by
  decide +kernel

/-- Verify centers 721 through 736 from the shared integer table. -/
private theorem flat_736 : shortBatch 720 16 = true := by
  decide +kernel

/-- Verify centers 737 through 752 from the shared integer table. -/
private theorem flat_752 : shortBatch 736 16 = true := by
  decide +kernel

/-- Verify centers 753 through 768 from the shared integer table. -/
private theorem flat_768 : shortBatch 752 16 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_768 : shortBatch 704 64 = true := by
  exact
    short_batch_join (j := 32) (k := 32) (short_batch_join (k := 16) flat_720 flat_736)
      (short_batch_join (k := 16) flat_752 flat_768)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
