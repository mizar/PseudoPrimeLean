/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 0 through 7 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 0. -/
theorem sine_batch_0 : sineBatch 0 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 1. -/
theorem sine_batch_1 : sineBatch 1 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 2. -/
theorem sine_batch_2 : sineBatch 2 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 3. -/
theorem sine_batch_3 : sineBatch 3 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 4. -/
theorem sine_batch_4 : sineBatch 4 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 5. -/
theorem sine_batch_5 : sineBatch 5 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 6. -/
theorem sine_batch_6 : sineBatch 6 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 7. -/
theorem sine_batch_7 : sineBatch 7 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
