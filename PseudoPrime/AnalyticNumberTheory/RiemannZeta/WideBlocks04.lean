/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 12 through 14 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 12. -/
theorem wide_batch_12 : wideBatch 12 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 13. -/
theorem wide_batch_13 : wideBatch 13 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 14. -/
theorem wide_batch_14 : wideBatch 14 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
