/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 8 through 15 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 8. -/
theorem sine_batch_8 : sineBatch 8 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 9. -/
theorem sine_batch_9 : sineBatch 9 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 10. -/
theorem sine_batch_10 : sineBatch 10 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 11. -/
theorem sine_batch_11 : sineBatch 11 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 12. -/
theorem sine_batch_12 : sineBatch 12 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 13. -/
theorem sine_batch_13 : sineBatch 13 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 14. -/
theorem sine_batch_14 : sineBatch 14 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 15. -/
theorem sine_batch_15 : sineBatch 15 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
