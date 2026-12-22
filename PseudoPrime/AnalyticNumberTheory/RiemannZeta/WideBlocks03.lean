/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 9 through 11 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 9. -/
theorem wide_batch_9 : wideBatch 9 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 10. -/
theorem wide_batch_10 : wideBatch 10 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 11. -/
theorem wide_batch_11 : wideBatch 11 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
