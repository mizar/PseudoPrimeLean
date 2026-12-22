/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 96 through 98 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 96. -/
theorem wide_batch_96 : wideBatch 96 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 97. -/
theorem wide_batch_97 : wideBatch 97 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 98. -/
theorem wide_batch_98 : wideBatch 98 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
