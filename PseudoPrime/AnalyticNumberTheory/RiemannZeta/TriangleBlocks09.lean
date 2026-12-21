/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 72 through 79 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 72. -/
theorem sine_batch_72 : sineBatch 72 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 73. -/
theorem sine_batch_73 : sineBatch 73 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 74. -/
theorem sine_batch_74 : sineBatch 74 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 75. -/
theorem sine_batch_75 : sineBatch 75 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 76. -/
theorem sine_batch_76 : sineBatch 76 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 77. -/
theorem sine_batch_77 : sineBatch 77 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 78. -/
theorem sine_batch_78 : sineBatch 78 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 79. -/
theorem sine_batch_79 : sineBatch 79 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
