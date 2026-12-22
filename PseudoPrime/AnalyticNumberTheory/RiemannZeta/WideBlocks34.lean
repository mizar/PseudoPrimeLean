/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 102 through 104 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 102. -/
theorem wide_batch_102 : wideBatch 102 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 103. -/
theorem wide_batch_103 : wideBatch 103 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 104. -/
theorem wide_batch_104 : wideBatch 104 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
