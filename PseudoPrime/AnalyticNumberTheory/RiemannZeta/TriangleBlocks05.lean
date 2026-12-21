/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 40 through 47 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 40. -/
theorem sine_batch_40 : sineBatch 40 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 41. -/
theorem sine_batch_41 : sineBatch 41 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 42. -/
theorem sine_batch_42 : sineBatch 42 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 43. -/
theorem sine_batch_43 : sineBatch 43 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 44. -/
theorem sine_batch_44 : sineBatch 44 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 45. -/
theorem sine_batch_45 : sineBatch 45 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 46. -/
theorem sine_batch_46 : sineBatch 46 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 47. -/
theorem sine_batch_47 : sineBatch 47 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
