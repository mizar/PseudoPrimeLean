/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 126 through 128 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 126. -/
theorem wide_batch_126 : wideBatch 126 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 127. -/
theorem wide_batch_127 : wideBatch 127 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 128. -/
theorem wide_batch_128 : wideBatch 128 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
