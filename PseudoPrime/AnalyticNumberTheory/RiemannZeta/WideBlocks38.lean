/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 114 through 116 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 114. -/
theorem wide_batch_114 : wideBatch 114 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 115. -/
theorem wide_batch_115 : wideBatch 115 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 116. -/
theorem wide_batch_116 : wideBatch 116 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
