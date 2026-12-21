/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 88 through 95 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 88. -/
theorem sine_batch_88 : sineBatch 88 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 89. -/
theorem sine_batch_89 : sineBatch 89 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 90. -/
theorem sine_batch_90 : sineBatch 90 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 91. -/
theorem sine_batch_91 : sineBatch 91 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 92. -/
theorem sine_batch_92 : sineBatch 92 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 93. -/
theorem sine_batch_93 : sineBatch 93 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 94. -/
theorem sine_batch_94 : sineBatch 94 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 95. -/
theorem sine_batch_95 : sineBatch 95 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
