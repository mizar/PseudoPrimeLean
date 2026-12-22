/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 87 through 89 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 87. -/
theorem wide_batch_87 : wideBatch 87 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 88. -/
theorem wide_batch_88 : wideBatch 88 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 89. -/
theorem wide_batch_89 : wideBatch 89 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
