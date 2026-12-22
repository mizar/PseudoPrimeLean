/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 69 through 71 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 69. -/
theorem wide_batch_69 : wideBatch 69 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 70. -/
theorem wide_batch_70 : wideBatch 70 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 71. -/
theorem wide_batch_71 : wideBatch 71 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
