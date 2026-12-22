/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 120 through 122 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 120. -/
theorem wide_batch_120 : wideBatch 120 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 121. -/
theorem wide_batch_121 : wideBatch 121 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 122. -/
theorem wide_batch_122 : wideBatch 122 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
