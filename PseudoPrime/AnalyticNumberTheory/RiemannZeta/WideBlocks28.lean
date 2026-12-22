/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 84 through 86 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 84. -/
theorem wide_batch_84 : wideBatch 84 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 85. -/
theorem wide_batch_85 : wideBatch 85 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 86. -/
theorem wide_batch_86 : wideBatch 86 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
