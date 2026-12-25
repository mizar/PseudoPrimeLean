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

/-! # Packed endpoint checks for centers 385 through 512 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Discard each group's reduction cache before evaluating the next one.
set_option Elab.async false

/-- Verify centers 385 through 416 from the shared integer table. -/
private theorem flat_416 : shortBatch 384 32 = true := by
  decide +kernel

/-- Verify centers 417 through 448 from the shared integer table. -/
private theorem flat_448 : shortBatch 416 32 = true := by
  decide +kernel

/-- Verify centers 449 through 480 from the shared integer table. -/
private theorem flat_480 : shortBatch 448 32 = true := by
  decide +kernel

/-- Verify centers 481 through 512 from the shared integer table. -/
private theorem flat_512 : shortBatch 480 32 = true := by
  decide +kernel

/-- Combine the four adjacent groups without assuming any preceding zero certificates. -/
theorem flat_through_512 : shortBatch 384 128 = true := by
  exact
    short_batch_join (j := 64) (k := 64) (short_batch_join (k := 32) flat_416 flat_448)
      (short_batch_join (k := 32) flat_480 flat_512)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
