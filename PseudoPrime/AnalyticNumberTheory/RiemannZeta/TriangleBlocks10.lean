/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 80 through 87 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 80. -/
theorem sine_batch_80 : sineBatch 80 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 81. -/
theorem sine_batch_81 : sineBatch 81 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 82. -/
theorem sine_batch_82 : sineBatch 82 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 83. -/
theorem sine_batch_83 : sineBatch 83 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 84. -/
theorem sine_batch_84 : sineBatch 84 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 85. -/
theorem sine_batch_85 : sineBatch 85 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 86. -/
theorem sine_batch_86 : sineBatch 86 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 87. -/
theorem sine_batch_87 : sineBatch 87 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
