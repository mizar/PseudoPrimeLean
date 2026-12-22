/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 93 through 95 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 93. -/
theorem wide_batch_93 : wideBatch 93 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 94. -/
theorem wide_batch_94 : wideBatch 94 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 95. -/
theorem wide_batch_95 : wideBatch 95 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
