/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 105 through 107 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 105. -/
theorem wide_batch_105 : wideBatch 105 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 106. -/
theorem wide_batch_106 : wideBatch 106 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 107. -/
theorem wide_batch_107 : wideBatch 107 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
