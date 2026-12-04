/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapCurvCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapEndpointCert

/-! # Checked finite K186 budget -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked finite interval closes the K186 budget used in the
uniform Korselt triple case. -/
theorem k186_finite_budget : K186FiniteBudget := by
  exact k186_budget_of_gap_cells k186_gap_left_checked k186_gap_right_checked k186_gap_curv_checked

end PseudoPrime.PrimeTestBounds.MillerRabin
