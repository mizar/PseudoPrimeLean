/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 56 through 63 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 56. -/
theorem sine_batch_56 : sineBatch 56 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 57. -/
theorem sine_batch_57 : sineBatch 57 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 58. -/
theorem sine_batch_58 : sineBatch 58 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 59. -/
theorem sine_batch_59 : sineBatch 59 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 60. -/
theorem sine_batch_60 : sineBatch 60 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 61. -/
theorem sine_batch_61 : sineBatch 61 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 62. -/
theorem sine_batch_62 : sineBatch 62 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 63. -/
theorem sine_batch_63 : sineBatch 63 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
