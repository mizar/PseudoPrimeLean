/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 24 through 31 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 24. -/
theorem sine_batch_24 : sineBatch 24 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 25. -/
theorem sine_batch_25 : sineBatch 25 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 26. -/
theorem sine_batch_26 : sineBatch 26 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 27. -/
theorem sine_batch_27 : sineBatch 27 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 28. -/
theorem sine_batch_28 : sineBatch 28 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 29. -/
theorem sine_batch_29 : sineBatch 29 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 30. -/
theorem sine_batch_30 : sineBatch 30 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 31. -/
theorem sine_batch_31 : sineBatch 31 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
