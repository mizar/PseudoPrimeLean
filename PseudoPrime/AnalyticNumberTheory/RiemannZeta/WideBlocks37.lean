/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 111 through 113 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 111. -/
theorem wide_batch_111 : wideBatch 111 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 112. -/
theorem wide_batch_112 : wideBatch 112 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 113. -/
theorem wide_batch_113 : wideBatch 113 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
