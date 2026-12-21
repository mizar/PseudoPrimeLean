/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 48 through 55 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 48. -/
theorem sine_batch_48 : sineBatch 48 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 49. -/
theorem sine_batch_49 : sineBatch 49 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 50. -/
theorem sine_batch_50 : sineBatch 50 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 51. -/
theorem sine_batch_51 : sineBatch 51 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 52. -/
theorem sine_batch_52 : sineBatch 52 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 53. -/
theorem sine_batch_53 : sineBatch 53 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 54. -/
theorem sine_batch_54 : sineBatch 54 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 55. -/
theorem sine_batch_55 : sineBatch 55 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
