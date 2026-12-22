/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 54 through 56 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 54. -/
theorem wide_batch_54 : wideBatch 54 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 55. -/
theorem wide_batch_55 : wideBatch 55 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 56. -/
theorem wide_batch_56 : wideBatch 56 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
