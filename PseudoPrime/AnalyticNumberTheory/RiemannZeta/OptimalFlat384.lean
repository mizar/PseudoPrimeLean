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

/-! # Packed endpoint checks for centers 257 through 384 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 257 through 288 from the shared integer table. -/
private theorem flat_288 : shortBatch 256 32 = true := by
  decide +kernel

/-- Verify centers 289 through 320 from the shared integer table. -/
private theorem flat_320 : shortBatch 288 32 = true := by
  decide +kernel

/-- Verify centers 321 through 352 from the shared integer table. -/
private theorem flat_352 : shortBatch 320 32 = true := by
  decide +kernel

/-- Verify centers 353 through 384 from the shared integer table. -/
private theorem flat_384 : shortBatch 352 32 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_384 : shortBatch 256 128 = true := by
  exact
    short_batch_join (j := 64) (k := 64) (short_batch_join (k := 32) flat_288 flat_320)
      (short_batch_join (k := 32) flat_352 flat_384)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
