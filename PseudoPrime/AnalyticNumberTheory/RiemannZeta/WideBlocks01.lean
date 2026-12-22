/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideProposals

/-! # Extended sine blocks 3 through 5 -/

public section

-- Bound peak memory by reducing only one large block at a time.
set_option Elab.async false

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Verify the two overlaps and all residuals in block 3. -/
theorem wide_batch_3 : wideBatch 3 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 4. -/
theorem wide_batch_4 : wideBatch 4 = true := by decide +kernel

/-- Verify the two overlaps and all residuals in block 5. -/
theorem wide_batch_5 : wideBatch 5 = true := by decide +kernel

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
