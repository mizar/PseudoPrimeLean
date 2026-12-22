/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 21 through 23 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 21. -/
theorem wide_batch_21 : wideBatch 21 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 22. -/
theorem wide_batch_22 : wideBatch 22 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 23. -/
theorem wide_batch_23 : wideBatch 23 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
