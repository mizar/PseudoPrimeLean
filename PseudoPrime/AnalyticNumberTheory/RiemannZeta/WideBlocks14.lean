/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 42 through 44 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 42. -/
theorem wide_batch_42 : wideBatch 42 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 43. -/
theorem wide_batch_43 : wideBatch 43 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 44. -/
theorem wide_batch_44 : wideBatch 44 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
