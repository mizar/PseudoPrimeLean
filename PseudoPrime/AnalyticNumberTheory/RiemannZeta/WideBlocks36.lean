/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 108 through 110 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 108. -/
theorem wide_batch_108 : wideBatch 108 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 109. -/
theorem wide_batch_109 : wideBatch 109 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 110. -/
theorem wide_batch_110 : wideBatch 110 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
