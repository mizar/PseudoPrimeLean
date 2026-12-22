/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 132 through 134 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 132. -/
theorem wide_batch_132 : wideBatch 132 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 133. -/
theorem wide_batch_133 : wideBatch 133 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 134. -/
theorem wide_batch_134 : wideBatch 134 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
