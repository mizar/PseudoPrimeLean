/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 64 through 71 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 64. -/
theorem sine_batch_64 : sineBatch 64 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 65. -/
theorem sine_batch_65 : sineBatch 65 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 66. -/
theorem sine_batch_66 : sineBatch 66 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 67. -/
theorem sine_batch_67 : sineBatch 67 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 68. -/
theorem sine_batch_68 : sineBatch 68 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 69. -/
theorem sine_batch_69 : sineBatch 69 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 70. -/
theorem sine_batch_70 : sineBatch 70 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 71. -/
theorem sine_batch_71 : sineBatch 71 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
