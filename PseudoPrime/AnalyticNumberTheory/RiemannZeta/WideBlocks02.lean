/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 6 through 8 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 6. -/
theorem wide_batch_6 : wideBatch 6 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 7. -/
theorem wide_batch_7 : wideBatch 7 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 8. -/
theorem wide_batch_8 : wideBatch 8 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
