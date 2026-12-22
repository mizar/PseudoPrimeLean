/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 51 through 53 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 51. -/
theorem wide_batch_51 : wideBatch 51 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 52. -/
theorem wide_batch_52 : wideBatch 52 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 53. -/
theorem wide_batch_53 : wideBatch 53 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
