/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 16 through 23 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 16. -/
theorem sine_batch_16 : sineBatch 16 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 17. -/
theorem sine_batch_17 : sineBatch 17 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 18. -/
theorem sine_batch_18 : sineBatch 18 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 19. -/
theorem sine_batch_19 : sineBatch 19 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 20. -/
theorem sine_batch_20 : sineBatch 20 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 21. -/
theorem sine_batch_21 : sineBatch 21 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 22. -/
theorem sine_batch_22 : sineBatch 22 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 23. -/
theorem sine_batch_23 : sineBatch 23 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
