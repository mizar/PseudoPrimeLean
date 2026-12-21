/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals

/-! # Sine checks for blocks 32 through 39 -/

public section

-- Keep the temporary large integers of just one proof in memory at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check all column residuals and the signed sum for block 32. -/
theorem sine_batch_32 : sineBatch 32 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 33. -/
theorem sine_batch_33 : sineBatch 33 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 34. -/
theorem sine_batch_34 : sineBatch 34 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 35. -/
theorem sine_batch_35 : sineBatch 35 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 36. -/
theorem sine_batch_36 : sineBatch 36 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 37. -/
theorem sine_batch_37 : sineBatch 37 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 38. -/
theorem sine_batch_38 : sineBatch 38 = true := by decide +kernel

/-- Check all column residuals and the signed sum for block 39. -/
theorem sine_batch_39 : sineBatch 39 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
