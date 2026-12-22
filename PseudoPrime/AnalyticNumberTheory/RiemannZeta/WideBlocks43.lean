/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 129 through 131 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 129. -/
theorem wide_batch_129 : wideBatch 129 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 130. -/
theorem wide_batch_130 : wideBatch 130 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 131. -/
theorem wide_batch_131 : wideBatch 131 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
