/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 90 through 92 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 90. -/
theorem wide_batch_90 : wideBatch 90 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 91. -/
theorem wide_batch_91 : wideBatch 91 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 92. -/
theorem wide_batch_92 : wideBatch 92 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
