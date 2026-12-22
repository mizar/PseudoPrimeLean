/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 57 through 59 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 57. -/
theorem wide_batch_57 : wideBatch 57 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 58. -/
theorem wide_batch_58 : wideBatch 58 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 59. -/
theorem wide_batch_59 : wideBatch 59 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
